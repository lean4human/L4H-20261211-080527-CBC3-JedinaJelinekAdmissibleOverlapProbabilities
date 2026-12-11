import Mathlib

/-- The prefix and the increasing list of positions of the smallest values have
the same relative order. Positions and values are indexed from zero. -/
def wishpoolIsAdmissibleOverlap {n : ℕ} (A : Equiv.Perm (Fin n)) (j : ℕ) : Prop :=
  ∃ h : j ≤ n, ∃ positions : Fin j ↪o Fin n,
    (∀ i : Fin j, (A (positions i)).val < j) ∧
    ∀ i t : Fin j,
      (A (Fin.castLE h i) < A (Fin.castLE h t) ↔ A (positions i) < A (positions t))

noncomputable def wishpoolAdmissibleOverlaps {n : ℕ} (A : Equiv.Perm (Fin n)) : Finset ℕ := by
  classical
  exact (Finset.range (n + 1)).filter (wishpoolIsAdmissibleOverlap A)

noncomputable def wishpoolOverlapCount (X : Finset ℕ) (n : ℕ) : ℕ :=
  Nat.card {A : Equiv.Perm (Fin n) // wishpoolAdmissibleOverlaps A = insert n X}

def wishpoolOverlapWeight (X : Finset ℕ) (n j : ℕ) : ℕ :=
  (insert j X).sum fun m =>
    (Nat.choose (n - j) (j - m)) ^ 2 * Nat.factorial (n - j - (j - m))

def wishpool_target_prop : Prop :=
  ∀ (X : Finset ℕ) (hzero : 0 ∈ X), 1 ∈ X →
    let ℓ := X.max' ⟨0, hzero⟩
    (∀ n : ℕ, ℓ ≤ n →
      wishpoolOverlapCount X n +
          (Finset.Ioo ℓ n).sum (fun j => wishpoolOverlapCount X j * wishpoolOverlapWeight X n j) =
        wishpoolOverlapCount X ℓ * wishpoolOverlapWeight X n ℓ) ∧
    Filter.Tendsto (fun n : ℕ => (wishpoolOverlapCount X n : ℝ) / (n.factorial : ℝ))
      Filter.atTop
      (nhds ((wishpoolOverlapCount X ℓ : ℝ) / (ℓ.factorial : ℝ) ^ 2 -
        tsum (fun j : ℕ =>
          if ℓ < j then (wishpoolOverlapCount X j : ℝ) / (j.factorial : ℝ) ^ 2 else 0)))
