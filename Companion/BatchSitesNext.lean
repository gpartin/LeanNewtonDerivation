import Companion.BatchSites
open Lean Meta Elab Tactic
namespace LeanNewton.Weak.Drift.Certificate.Cert.Finite
open LeanEinstein LeanEinstein.Stage2 Stage1Native
set_option maxRecDepth 500000
set_option maxHeartbeats 100000000
theorem domain4 : shell 4 = pts 4 := shell_step 3 _ _ domain3 rfl rfl
theorem grid4 : inShell 4 (grid 4) := table_pf 4 _ _ domain4 rfl rfl
theorem domain5 : shell 5 = pts 5 := shell_step 4 _ _ domain4 rfl rfl
theorem grid5 : inShell 5 (grid 5) := table_pf 5 _ _ domain5 rfl rfl
theorem domain6 : shell 6 = pts 6 := shell_step 5 _ _ domain5 rfl rfl
theorem grid6 : inShell 6 (grid 6) := table_pf 6 _ _ domain6 rfl rfl
