import Companion.BatchExtend
import Companion.BatchWeights
open Lean Meta Elab Tactic
namespace LeanNewton.Weak.Drift.Certificate.Cert.Finite
open LeanEinstein LeanEinstein.Stage2 Stage1Native
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
extend_grid 4
cache_flux 4
