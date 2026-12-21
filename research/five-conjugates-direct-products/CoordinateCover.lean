-- SPDX-License-Identifier: CC-BY-4.0
import Target
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

namespace SolvableCoordinateCover

variable {G : Type*} [Group G] [Fintype G]

/-- Conjugators that fail to exclude the given representative. -/
noncomputable def badConjugators (K : Subgroup G) (b : G) : Finset G := by
  classical
  exact Finset.univ.filter fun x => x * b * x⁻¹ ∈ K

/-- The representatives can share a coordinate if the sum of their bad
conjugator counts is smaller than the size of the group. -/
theorem avoids_coordinate_batch (K : Subgroup G) (batch : Finset G)
    (bound : (∑ b ∈ batch, (badConjugators K b).card) < Fintype.card G) :
    ∃ x : G, ∀ b ∈ batch, x * b * x⁻¹ ∉ K := by
  classical
  have unionBound : (batch.biUnion (badConjugators K)).card < (Finset.univ : Finset G).card :=
    Finset.card_biUnion_le.trans_lt (by simpa only [Finset.card_univ] using bound)
  obtain ⟨x, _, avoided⟩ := Finset.exists_mem_notMem_of_card_lt_card unionBound
  refine ⟨x, fun b inBatch failure => avoided (Finset.mem_biUnion.mpr ⟨b, inBatch, ?_⟩)⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, failure⟩

/-- If the batches cover a nonidentity power of each nonidentity element
in the first subgroup, excluding the batches gives a trivial intersection. -/
theorem trivial_intersection_of_batches {m : ℕ} (H : Fin (m + 1) → Subgroup G)
    (batch : Fin m → Finset G)
    (cover : ∀ g ∈ H 0, g ≠ 1 →
      ∃ j, ∃ b ∈ batch j, b ∈ Subgroup.zpowers g)
    (bound : ∀ j, (∑ b ∈ batch j, (badConjugators (H j.succ) b).card) < Fintype.card G) :
    ∃ x : Fin (m + 1) → G, x 0 = 1 ∧
      ∀ g : G, (∀ i, x i * g * (x i)⁻¹ ∈ H i) → g = 1 := by
  classical
  have existsAvoiding (j : Fin m) :
      ∃ z : G, ∀ b ∈ batch j, z * b * z⁻¹ ∉ H j.succ :=
    avoids_coordinate_batch (G := G) (H j.succ) (batch j) (bound j)
  let x (j : Fin m) : G := Classical.choose (existsAvoiding j)
  have avoids (j : Fin m) : ∀ b ∈ batch j, x j * b * (x j)⁻¹ ∉ H j.succ :=
    Classical.choose_spec (existsAvoiding j)
  refine ⟨Fin.cons 1 x, Fin.cons_zero _ _, ?_⟩
  intro g hg
  by_contra nonidentity
  have inFirst : g ∈ H 0 := by
    have first := hg 0
    rwa [Fin.cons_zero, one_mul, inv_one, mul_one] at first
  obtain ⟨j, b, inBatch, inPowers⟩ := cover g inFirst nonidentity
  have generator :
      g ∈ (H j.succ).comap (MulAut.conj (x j)).toMonoidHom := by
    change x j * g * (x j)⁻¹ ∈ H j.succ
    have atCoordinate := hg j.succ
    rwa [Fin.cons_succ] at atCoordinate
  have bIn := (Subgroup.zpowers_le.mpr generator) inPowers
  exact avoids j b inBatch bIn

end SolvableCoordinateCover

#print axioms SolvableCoordinateCover.avoids_coordinate_batch
#print axioms SolvableCoordinateCover.trivial_intersection_of_batches
