module

public meta import Lean.Elab.Command
public meta import LeanSearchClient.Basic

public meta section

register_option gigalean.queries : Nat :=
  { defValue := 6
    descr := "Maximum number of results for #gigalean and #gigalean_paper (1–100)" }

register_option gigalean.repo : String :=
  { defValue := ""
    descr := "Restrict #gigalean to an owner/repository" }

namespace LeanSearchClient.GigaLean

open Lean Elab Command

inductive Search where
  | declarations
  | papers
  deriving BEq, Hashable

def Search.formatResults (search : Search) (json : Json) (limit : Nat) :
    Except String (Array String) := do
  if let .ok err := json.getObjVal? "error" then
    throw s!"GigaLean returned an error: {err}"
  let key := match search with
    | .declarations => "hits"
    | .papers => "papers"
  let rows ← json.getObjValAs? (Array Json) key
  rows[:limit].toArray.mapM fun row => do
    let repo ← row.getObjValAs? String "repo"
    let url ← row.getObjValAs? String "url"
    match search with
    | .declarations =>
      let name ← row.getObjValAs? String "name"
      let kind ← row.getObjValAs? String "kind"
      let sig ← row.getObjValAs? String "type_sig"
      let path ← row.getObjValAs? String "path"
      return s!"{kind} {name} {sig}\n{repo} • {path}\n{url}"
    | .papers =>
      let id ← row.getObjValAs? String "paper_id"
      let count ← row.getObjValAs? Nat "file_count"
      let unit := if count == 1 then "file" else "files"
      return s!"{id} • {repo} ({count} {unit})\n{url}"

initialize cache : IO.Ref (Std.HashMap (Search × String × String × Nat) (Array String)) ←
  IO.mkRef {}

def Search.run (search : Search) (query : String) : CommandElabM Unit := do
  let query := query.trimAscii.toString
  if query.isEmpty then
    throwError "Enter a nonempty public GigaLean query"
  let opts ← getOptions
  let limit := gigalean.queries.get opts
  unless 1 ≤ limit && limit ≤ 100 do
    throwError "Set gigalean.queries to a value between 1 and 100"
  let repo := if search == .declarations then gigalean.repo.get opts else ""
  let key := (search, query, repo, limit)
  let results ← match (← cache.get).get? key with
    | some rows => pure rows
    | none => do
      let base := (← IO.getEnv "LEANSEARCHCLIENT_GIGALEAN_API_URL").getD
        "https://api.gigalean.org"
      let endpoint := match search with
        | .declarations => "typesearch"
        | .papers => "papers"
      let mut args := #["-q", "--silent", "--show-error", "--fail", "--get", "--globoff",
        "--proto", "=https,http", "--connect-timeout", "5", "--max-time", "30",
        "--user-agent", leansearchclient.useragent.get opts,
        "--data-urlencode", s!"q={query}", "--data-urlencode", s!"limit={limit}"]
      if search == .declarations then
        args := args ++ #["--data-urlencode", "include_upstream=false"]
        unless repo.isEmpty do
          args := args ++ #["--data-urlencode", s!"repo={repo}"]
      let url := s!"{base.dropSuffix "/"}/api/v1/{endpoint}"
      let out ← IO.Process.output { cmd := "curl", args := args ++ #["--url", url] }
      unless out.exitCode == 0 do
        throwError "GigaLean {endpoint} request failed: {out.stderr.trimAscii}"
      let .ok json := Json.parse out.stdout
        | throwError "GigaLean {endpoint} returned invalid JSON"
      match search.formatResults json limit with
      | .error e => throwError "Invalid GigaLean {endpoint} response: {e}"
      | .ok rows =>
        cache.modify fun m => m.insert key rows
        pure rows
  if results.isEmpty then
    logInfo "GigaLean search returned no results"
  else
    logInfo (String.intercalate "\n\n" results.toList)

/-- Search public Lean declarations by name, signature or conclusion with GigaLean.
Only the explicit query and search options are sent. Results may come from other projects. -/
elab "#gigalean" q:str : command => Search.declarations.run q.getString

/-- Search GigaLean for public formalizations by arXiv ID, paper slug or topic. -/
elab "#gigalean_paper" q:str : command => Search.papers.run q.getString

end LeanSearchClient.GigaLean
