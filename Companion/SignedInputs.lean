import Companion.SignedIntervals
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1600000
namespace Drift.Certificate
namespace Cert

def radI : R := ⟨1513046599999900000000,1513046600000100000000⟩
def timI : R := ⟨277008310249307400,277008310249307600⟩
def wellI : R := ⟨17664137923,17664137925⟩
def arI : R := ⟨92320012915448000000,92320012915451000000⟩
def aiI : R := ⟨38431955652701000000,38431955652704000000⟩
def brI : R := ⟨59629104053197000000,59629104053200000000⟩
def biI : R := ⟨80276833207424000000,80276833207427000000⟩
def bI : R := ⟨790865774697285000000,790865774697288000000⟩
def offI : R := ⟨863477462180000000000,863477462210000000000⟩
def erI : R := ⟨3065076307028000000,3065076307049000000⟩
def eiI : R := ⟨-2276718534380000000,-2276718534350000000⟩
def dbI : R := ⟨51406201427000000000,51406201427300000000⟩
def ddI : R := ⟨144831756270000000000,144831756300000000000⟩

theorem radI_ok : radI.ok χref := by
  norm_num [R.ok,radI,unit]

theorem timI_ok : timI.ok (1/361:ℝ) := by
  norm_num [R.ok,timI,unit]

theorem wellI_ok : wellI.ok (3/19^8:ℝ) := by
  norm_num [R.ok,wellI,unit]

theorem arI_ok : arI.ok LeanMetric.alpha.re := by
  have t := inputs.2.2.2.1
  rw [Set.mem_Icc] at t
  rw [R.ok]
  norm_num only [arI,unit,Int.cast_ofNat,Int.cast_neg]
  constructor <;> linarith only [t]

theorem aiI_ok : aiI.ok LeanMetric.alpha.im := by
  have t := inputs.2.2.2.2.1
  rw [Set.mem_Icc] at t
  rw [R.ok]
  norm_num only [aiI,unit,Int.cast_ofNat,Int.cast_neg]
  constructor <;> linarith only [t]

theorem brI_ok : brI.ok carrier.re := by
  have t := inputs.2.2.2.2.2.1
  rw [Set.mem_Icc] at t
  rw [R.ok]
  norm_num only [brI,unit,Int.cast_ofNat,Int.cast_neg]
  constructor <;> linarith only [t]

theorem biI_ok : biI.ok carrier.im := by
  have t := inputs.2.2.2.2.2.2.1
  rw [Set.mem_Icc] at t
  rw [R.ok]
  norm_num only [biI,unit,Int.cast_ofNat,Int.cast_neg]
  constructor <;> linarith only [t]

theorem bI_ok : bI.ok b0 := by
  have t := inputs.2.2.2.2.2.2.2.1
  rw [Set.mem_Icc] at t
  rw [R.ok]
  norm_num only [bI,unit,Int.cast_ofNat,Int.cast_neg]
  constructor <;> linarith only [t]

theorem offI_ok : offI.ok offset := by
  have t := inputs.2.2.2.2.2.2.2.2.1
  rw [Set.mem_Icc] at t
  rw [R.ok]
  norm_num only [offI,unit,Int.cast_ofNat,Int.cast_neg]
  constructor <;> linarith only [t]

theorem erI_ok : erI.ok slopeB.re := by
  have t := inputs.2.2.2.2.2.2.2.2.2.1
  rw [Set.mem_Icc] at t
  rw [R.ok]
  norm_num only [erI,unit,Int.cast_ofNat,Int.cast_neg]
  constructor <;> linarith only [t]

theorem eiI_ok : eiI.ok slopeB.im := by
  have t := inputs.2.2.2.2.2.2.2.2.2.2.1
  rw [Set.mem_Icc] at t
  rw [R.ok]
  norm_num only [eiI,unit,Int.cast_ofNat,Int.cast_neg]
  constructor <;> linarith only [t]

theorem dbI_ok : dbI.ok slopeb := by
  have t := inputs.2.2.2.2.2.2.2.2.2.2.2.1
  rw [Set.mem_Icc] at t
  rw [R.ok]
  norm_num only [dbI,unit,Int.cast_ofNat,Int.cast_neg]
  constructor <;> linarith only [t]

theorem ddI_ok : ddI.ok slopeD := by
  have t := inputs.2.2.2.2.2.2.2.2.2.2.2.2
  rw [Set.mem_Icc] at t
  rw [R.ok]
  norm_num only [ddI,unit,Int.cast_ofNat,Int.cast_neg]
  constructor <;> linarith only [t]

end Cert

end Drift.Certificate
end LeanNewton.Weak
end
