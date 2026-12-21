import Companion.FoldBoxes
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1200000
namespace Drift.Certificate

def total (u v w z x : ℂ) (a b c d : ℝ) :=
  a * skew x u + b * skew x v + c * 2 * skew x w + d * 4 * skew x z

theorem component_bounds (u v w z x4 x5 x6 x7 x8 : ℂ)
    (h0 : Box u (-3.6214714890000) (-3.6214710890000) (-8.3316673910000) (-8.3316669910000))
    (h1 : Box v (-0.0962885974700) (-0.0962885954700) 0.0222101421300 0.0222101441300)
    (h2 : Box w (-0.0964018257600) (-0.0964018237600) 0.0222942473600 0.0222942493600)
    (h3 : Box z (-0.0966282823400) (-0.0966282803400) 0.0224624578200 0.0224624598200)
    (h4 : Box x4 0.9750290086600 0.9750294086600 (-0.3512469121500) (-0.3512465121500))
    (h5 : Box x5 0.0030995786466 0.0030995788466 0.0042423860854 0.0042423862853)
    (h6 : Box x6 0.0031070621100 0.0031070623100 0.0042368274180 0.0042368276180)
    (h7 : Box x7 0.0017556664023 0.0017556666023 (-0.0023862427075) (-0.0023862425075))
    (h8 : Box x8 0.0017755956013 0.0017755958013 (-0.0024077544872) (-0.0024077542872)) :
    (-3782300000000000000000) ≤ 10^20 * (2 * total u v w z x4 2 (-6) 0 4) ∧
    ((-1327492943653900616) ≤ 10^20 * (2 * (1 * total u v w z x5 1 0 4 0)) ∧
     4900000000000000000 ≤ 10^20 * (2 * (-1 * total u v w z x7 1 0 4 0))) ∧
    (2298877347005796108 ≤ 10^20 * (2 * (2 * total u v w z x6 0 (-4) 4 2)) ∧
     900000000000000000 ≤ 10^20 * (2 * (-2 * total u v w z x8 0 (-4) 4 2))) ∧
    (767277934295172510 ≤ 10^20 * (2 * (1 * total u v w z x5 0 0 0 2)) ∧
     300000000000000000 ≤ 10^20 * (2 * (-1 * total u v w z x7 0 0 0 2))) ∧
    ((-6137897215639445308) ≤ 10^20 * (2 * (2 * total u v w z x6 2 0 2 2)) ∧
     19700000000000000000 ≤ 10^20 * (2 * (-2 * total u v w z x8 2 0 2 2))) ∧
    ((-3038034391901910756) ≤ 10^20 * (2 * (1 * total u v w z x5 2 4 4 0)) ∧
     9700000000000000000 ≤ 10^20 * (2 * (-1 * total u v w z x7 2 4 4 0))) := by
  obtain ⟨a0,b0⟩ := h0
  obtain ⟨a1,b1⟩ := h1
  obtain ⟨a2,b2⟩ := h2
  obtain ⟨a3,b3⟩ := h3
  obtain ⟨a4,b4⟩ := h4
  obtain ⟨a5,b5⟩ := h5
  obtain ⟨a6,b6⟩ := h6
  obtain ⟨a7,b7⟩ := h7
  obtain ⟨a8,b8⟩ := h8
  simp [total,skew,Complex.mul_im]
  dyadic_interval [prec := 84]

end Drift.Certificate
end LeanNewton.Weak
end
