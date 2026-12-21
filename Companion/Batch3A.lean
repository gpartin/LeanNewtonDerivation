import Companion.BatchSpeed
import Companion.BatchWeights
open Lean Meta Elab Tactic
namespace LeanNewton.Weak.Drift.Certificate.Cert.Finite
open LeanEinstein LeanEinstein.Stage2 Stage1Native
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

theorem part3_0 : covers 3 (batch_points 3 0 3) := by replay_slice 3 0 3
theorem part3_3 : covers 3 (batch_points 3 3 3) := by replay_slice 3 3 3
theorem part3_6 : covers 3 (batch_points 3 6 3) := by replay_slice 3 6 3
theorem part3_9 : covers 3 (batch_points 3 9 3) := by replay_slice 3 9 3
