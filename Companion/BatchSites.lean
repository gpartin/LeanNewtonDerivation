import Companion.BatchGeometry
open Lean Meta Elab Tactic
namespace LeanNewton.Weak.Drift.Certificate.Cert.Finite
open LeanEinstein LeanEinstein.Stage2 Stage1Native
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
theorem domain0 : shell 0 = pts 0 := rfl
theorem grid0 : inShell 0 (grid 0) := table_pf 0 _ _ domain0 rfl rfl
theorem domain1 : shell 1 = pts 1 := shell_step 0 _ _ domain0 rfl rfl
theorem grid1 : inShell 1 (grid 1) := table_pf 1 _ _ domain1 rfl rfl
theorem domain2 : shell 2 = pts 2 := shell_step 1 _ _ domain1 rfl rfl
theorem grid2 : inShell 2 (grid 2) := table_pf 2 _ _ domain2 rfl rfl
theorem domain3 : shell 3 = pts 3 := shell_step 2 _ _ domain2 rfl rfl
theorem grid3 : inShell 3 (grid 3) := table_pf 3 _ _ domain3 rfl rfl
