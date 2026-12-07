import Mathlib.Computability.Partrec
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

/-!
Aceska, Lort, Ripperger and Wilcher, arXiv:2611.10196v1, Question 1.9.
The balanced-weight model follows Definitions 1.4–1.5 and Theorem 1.7.
-/

open scoped BigOperators

abbrev DDMOGOrnamentCycles.Position (p L : ℕ) := Fin p × Fin L

open DDMOGOrnamentCycles

def DDMOGOrnamentCycles.predecessor {p L : ℕ} (x : Position p L) : Position p L :=
  (x.1, ⟨(x.2.val + L - 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt x.2.isLt)⟩)

def DDMOGOrnamentCycles.successor {p L : ℕ} (x : Position p L) : Position p L :=
  (x.1, ⟨(x.2.val + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt x.2.isLt)⟩)

/-- Each ornament label is the base order plus a distinct offset from one to pL. -/
def DDMOGOrnamentCycles.label {p L : ℕ} (n : ℕ) (e : Position p L ≃ Fin (p * L)) (x : Position p L) : ℤ :=
  (n : ℤ) + (e x).val + 1

def DDMOGOrnamentCycles.weight {p L : ℕ} (e : Position p L ≃ Fin (p * L)) (x : Position p L) : ℤ :=
  label 0 e (predecessor x) - label 0 e (successor x)

def DDMOGOrnamentCycles.sites {p L : ℕ} (e : Position p L ≃ Fin (p * L)) : Finset ℕ :=
  (Finset.univ.image fun x => (weight e x).natAbs).erase 0

def DDMOGOrnamentCycles.signedLabelSum {p L : ℕ} (n : ℕ) (e : Position p L ≃ Fin (p * L))
    (weightValue : ℤ) : ℤ :=
  ∑ x ∈ Finset.univ.filter (fun x => weight e x = weightValue), label n e x

/-- The base may be edgeless. At base label k the cross arcs preserve weight zero
    exactly when the ornament label sums at internal weights k and -k agree. -/
def DDMOGOrnamentCycles.Feasible (L s p : ℕ) : Prop :=
  3 ≤ L ∧ 0 < s ∧ 0 < p ∧
    ∃ (n : ℕ) (e : Position p L ≃ Fin (p * L)),
      (sites e).card = s ∧
      ∀ k ∈ sites e, k ≤ n ∧ signedLabelSum n e k = signedLabelSum n e (-(k : ℤ))

/-- A total computation returns the actual minimum for each valid input,
    or certifies that no count is feasible. -/
def wishpool_target_prop : Prop :=
  ∃ minimumCount : ℕ × ℕ → Option ℕ,
    Computable minimumCount ∧
    ∀ L s : ℕ, 3 ≤ L → 1 ≤ s →
      match minimumCount (L, s) with
      | some p =>
          DDMOGOrnamentCycles.Feasible L s p ∧
            ∀ q : ℕ, q < p → ¬ DDMOGOrnamentCycles.Feasible L s q
      | none => ∀ p : ℕ, ¬ DDMOGOrnamentCycles.Feasible L s p
