-- trureturing-ref: e9f306d23b3c52f8cd5108ce0dcfc77de5d68c38
import Target
import D5.S3.Combinatorics.Permutation.JedinaJelinekAdmissibleOverlaps

-- The overlap comparison uses the same rank and position definitions as the
-- fixed upstream theorem. The correspondence lemmas come from the handoff.
open D5.S3.Combinatorics.Permutation.JedinaJelinekAdmissibleOverlaps

open private pattern from D5.S3.Combinatorics.Permutation.JedinaJelinekOverlapFibers
open private pattern_rank from D5.S3.Combinatorics.Permutation.JedinaJelinekOverlapFibers
open private card_perm_map from D5.S3.Combinatorics.Permutation.JedinaJelinekOverlapFibers
open private smallPositions from D5.S3.Combinatorics.Permutation.JedinaJelinekOverlapFibers
open private card_smallPositions from D5.S3.Combinatorics.Permutation.JedinaJelinekOverlapFibers
open private mem_low from D5.S3.Combinatorics.Permutation.JedinaJelinekOverlapFibers
open private mem_smallPositions from D5.S3.Combinatorics.Permutation.JedinaJelinekOverlapFibers
open private smallestPattern from D5.S3.Combinatorics.Permutation.JedinaJelinekOverlapFibers
open private low from D5.S3.Combinatorics.Permutation.JedinaJelinekOverlapFibers
open private card_low from D5.S3.Combinatorics.Permutation.JedinaJelinekOverlapFibers
open private orderEmb_low from D5.S3.Combinatorics.Permutation.JedinaJelinekOverlapFibers

set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option relaxedAutoImplicit false

private theorem wishpool_pattern_lt_iff {n j : ℕ} (π : Equiv.Perm (Fin n))
    (positions : Finset (Fin n)) (hcard : positions.card = j) (i t : Fin j) :
    pattern π positions hcard i < pattern π positions hcard t ↔
      π (positions.orderEmbOfFin hcard i) < π (positions.orderEmbOfFin hcard t) := by
  rw [pattern_rank π positions hcard i, pattern_rank π positions hcard t]
  exact ((positions.map π.toEmbedding).orderEmbOfFin (card_perm_map π hcard)).lt_iff_lt.symm

private theorem wishpool_perm_eq_of_lt {j : ℕ} (σ τ : Equiv.Perm (Fin j))
    (hagrees : ∀ i t : Fin j, σ i < σ t ↔ τ i < τ t) : σ = τ := by
  let f : Fin j → Fin j := fun i => τ (σ.symm i)
  have hmono : StrictMono f := by
    intro i t hit
    change τ (σ.symm i) < τ (σ.symm t)
    apply (hagrees (σ.symm i) (σ.symm t)).mp
    simpa only [Equiv.apply_symm_apply] using hit
  have hcard : (Finset.univ : Finset (Fin j)).card = j := by simp
  have hcanonical : f = (Finset.univ : Finset (Fin j)).orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique hcard (fun _ => Finset.mem_univ _) hmono
  have hid : (fun i : Fin j => i) = (Finset.univ : Finset (Fin j)).orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique hcard (fun _ => Finset.mem_univ _) (fun _ _ hlt => hlt)
  apply Equiv.ext
  intro i
  have hi := congrFun (hcanonical.trans hid.symm) (σ i)
  change τ (σ.symm (σ i)) = σ i at hi
  simpa only [Equiv.symm_apply_apply] using hi.symm

private theorem wishpool_overlap_iff_pattern {n j : ℕ} (π : Equiv.Perm (Fin n))
    (h : j ≤ n) :
    wishpoolIsAdmissibleOverlap π j ↔ smallestPattern π h = prefixPattern π h := by
  let positions := (smallPositions π h).orderEmbOfFin (card_smallPositions π h)
  have hpos (i : Fin j) : (π (positions i)).val < j :=
    mem_low.mp ((mem_smallPositions π h).mp
      ((smallPositions π h).orderEmbOfFin_mem (card_smallPositions π h) i))
  have hsmall (i t : Fin j) :
      smallestPattern π h i < smallestPattern π h t ↔ π (positions i) < π (positions t) :=
    wishpool_pattern_lt_iff π (smallPositions π h) (card_smallPositions π h) i t
  have hprefix (i t : Fin j) :
      prefixPattern π h i < prefixPattern π h t ↔
        π (Fin.castLE h i) < π (Fin.castLE h t) := by
    simpa only [prefixPattern, orderEmb_low] using
      (wishpool_pattern_lt_iff π (low h) (card_low h) i t)
  unfold wishpoolIsAdmissibleOverlap
  constructor
  · rintro ⟨hj, selected, hselected, hagree⟩
    have hselectedEq : selected = positions :=
      Finset.orderEmbOfFin_unique' (card_smallPositions π h)
        (fun i => (mem_smallPositions π h).mpr (mem_low.mpr (hselected i)))
    apply wishpool_perm_eq_of_lt
    intro i t
    have hcompare := hagree i t
    rw [hselectedEq] at hcompare
    exact (hsmall i t).trans (hcompare.symm.trans (hprefix i t).symm)
  · intro hpatterns
    refine ⟨h, positions, hpos, fun i t => ?_⟩
    exact (hprefix i t).symm.trans (by simpa only [hpatterns] using hsmall i t)

private theorem wishpool_mem_admissible_iff {n j : ℕ} (π : Equiv.Perm (Fin n)) :
    j ∈ wishpoolAdmissibleOverlaps π ↔ j ∈ admissibleOverlaps π := by
  classical
  simp only [wishpoolAdmissibleOverlaps, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  by_cases hj : j ≤ n
  · simpa only [hj, true_and, mem_admissibleOverlaps_iff π hj] using
      (wishpool_overlap_iff_pattern π hj)
  · constructor
    · rintro ⟨hle, _⟩
      exact (hj hle).elim
    · intro hmem
      obtain ⟨hle, _⟩ := mem_admissibleOverlaps.mp hmem
      exact (hj hle).elim

private theorem wishpoolAdmissibleOverlaps_eq {n : ℕ} (π : Equiv.Perm (Fin n)) :
    wishpoolAdmissibleOverlaps π = admissibleOverlaps π :=
  Finset.ext fun _ => wishpool_mem_admissible_iff π

private theorem wishpoolOverlapCount_eq (X : Finset ℕ) (n : ℕ) :
    wishpoolOverlapCount X n = overlapCount X n := by
  unfold wishpoolOverlapCount overlapCount
  simp only [wishpoolAdmissibleOverlaps_eq]

private theorem wishpoolOverlapWeight_eq (X : Finset ℕ) (n j : ℕ) :
    wishpoolOverlapWeight X n j = overlapWeight X n j := rfl

/-- The upstream recurrence and limit for the exact event in the frozen target. -/
theorem wishpool_solution : wishpool_target_prop := by
  intro X hzero hone
  simpa only [← wishpoolOverlapCount_eq, ← wishpoolOverlapWeight_eq] using
    D5.S3.Combinatorics.Permutation.JedinaJelinekAdmissibleOverlaps.result X hzero hone
