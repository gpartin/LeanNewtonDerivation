import Companion.BatchSpeed
import Companion.BatchWeights
open Lean Meta Elab Tactic
namespace LeanNewton.Weak.Drift.Certificate.Cert.Finite
open LeanEinstein LeanEinstein.Stage2 Stage1Native
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

theorem part3_12 : covers 3 (batch_points 3 12 3) := by replay_slice 3 12 3
theorem part3_15 : covers 3 (batch_points 3 15 3) := by replay_slice 3 15 3
theorem part3_18 : covers 3 (batch_points 3 18 3) := by replay_slice 3 18 3
theorem part3_21 : covers 3 (batch_points 3 21 3) := by replay_slice 3 21 3
theorem part3_24 : covers 3 (batch_points 3 24 3) := by replay_slice 3 24 3
theorem part3_27 : covers 3 (batch_points 3 27 3) := by replay_slice 3 27 3
theorem part3_30 : covers 3 (batch_points 3 30 3) := by replay_slice 3 30 3
theorem part3_33 : covers 3 (batch_points 3 33 3) := by replay_slice 3 33 3
theorem part3_36 : covers 3 (batch_points 3 36 3) := by replay_slice 3 36 3
theorem part3_39 : covers 3 (batch_points 3 39 3) := by replay_slice 3 39 3
theorem part3_42 : covers 3 (batch_points 3 42 3) := by replay_slice 3 42 3
theorem part3_45 : covers 3 (batch_points 3 45 3) := by replay_slice 3 45 3
