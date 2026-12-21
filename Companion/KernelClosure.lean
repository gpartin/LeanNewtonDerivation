import Companion.SignedWindow
import Companion.KernelCentral
import Companion.KernelOuter
import Companion.KernelBatch0
import Companion.KernelBatch1
import Companion.KernelBatch2
import Companion.KernelBatch3

namespace LeanNewton.Weak.Drift.Certificate.Cert
open LeanNewton.Weak.Drift.Certificate.Cert.Finite
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

private theorem join {x y : List Entry} (h : rowsOK data x) (k : rowsOK data y) :
    rowsOK data (x ++ y) := by
  unfold rowsOK at *
  rw [List.all_append,h,k]
  rfl

/-- Disjoint consecutive pieces cover precisely the original comparison list. -/
theorem rows_checked : rowsOK data bounds := by
  have c : rowsOK data ((bounds.drop 0).take 1) := rowsCentral
  have b0 := join c (join rowsOuter rows5)
  have b1 := join rows9 (join rows13 rows17)
  have b2 := join rows21 (join rows25 rows29)
  have b3 := join rows33 (join rows37 rows41)
  have b4 := join rows45 (join rows49 rows53)
  have combine := join (join b0 b1) (join b2 (join b3 b4))
  let xs := fun (i n : ℕ) => (bounds.drop i).take n
  have order : ((xs 0 1 ++ (xs 1 4 ++ xs 5 4)) ++ (xs 9 4 ++ (xs 13 4 ++ xs 17 4))) ++
      ((xs 21 4 ++ (xs 25 4 ++ xs 29 4)) ++ ((xs 33 4 ++ (xs 37 4 ++ xs 41 4)) ++
        (xs 45 4 ++ (xs 49 4 ++ xs 53 2)))) = bounds := by rfl
  unfold xs at order
  rw [order] at combine
  exact combine

theorem all_pass : bounds.all pass = true := by
  have t := rows_checked
  rw [← checked_push] at t
  have e : pass = verdict (pairs radiusTwo) := by
    funext i
    unfold pass verdict
    rw [link]
  rw [e]
  exact t

theorem kernel_checked : checkAll = true := by
  let run (e : Entry) := decide
    (e.lo4 ≤ (calculate (contributions sharedArea) (coords e)).im.l)
  have e : run = pass := by
    funext i
    unfold run pass
    rw [calculate_eq]
  exact (congrArg (List.all bounds) e).trans all_pass

theorem both_bounds (n : ℕ) (hn : 3 ≤ n) : Encloses n :=
  transfer kernel_checked n hn

end LeanNewton.Weak.Drift.Certificate.Cert
