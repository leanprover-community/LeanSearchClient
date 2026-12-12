module

public meta import LeanSearchClient

public meta section

open Lean LeanSearchClient.GigaLean

/-- error: Enter a nonempty public GigaLean query -/
#guard_msgs in
#gigalean "   "

/-- error: Set gigalean.queries to a value between 1 and 100 -/
#guard_msgs in
set_option gigalean.queries 101 in
#gigalean_paper "2501.03234"

private def hit := Json.mkObj [
  ("name", "Nat.add_comm"), ("kind", "theorem"), ("type_sig", "(n m : Nat) : n + m = m + n"),
  ("repo", "example/analysis"), ("path", "Analysis.lean"), ("url", "https://example.org/A")]

private def paper := Json.mkObj [
  ("paper_id", "arXiv:2501.03234"), ("repo", "example/analysis"),
  ("file_count", toJson 1), ("url", "https://example.org/P")]

#guard (Search.declarations.formatResults (Json.mkObj [("hits", .arr #[hit, hit])]) 1).toOption ==
  some #["theorem Nat.add_comm (n m : Nat) : n + m = m + n\nexample/analysis • Analysis.lean\nhttps://example.org/A"]

#guard (Search.papers.formatResults (Json.mkObj [("papers", .arr #[paper])]) 6).toOption ==
  some #["arXiv:2501.03234 • example/analysis (1 file)\nhttps://example.org/P"]

#guard (Search.declarations.formatResults (Json.mkObj [("hits", .arr #[])]) 6).toOption == some #[]
#guard (Search.declarations.formatResults (Json.mkObj [("hits", .arr #[paper])]) 6).isOk == false
#guard (Search.papers.formatResults (Json.mkObj [("error", "unavailable")]) 6).isOk == false
