import Target
import Mathlib.Algebra.Group.Pi.Basic

namespace FiveSolvableConjugates

def HasTrivialIntersection (G : Type*) [Group G] (n : ℕ) : Prop :=
  ∀ H : Fin n → Subgroup G, (∀ t, Group.IsSolvable (H t)) →
    ∃ x : Fin n → G, ∀ g : G, (∀ t, x t * g * (x t)⁻¹ ∈ H t) → g = 1

/-- Solvable subgroup projections can be handled independently in each factor,
even when the original subgroups are not products. -/
theorem of_pi {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] {n : ℕ}
    (factors : ∀ i, HasTrivialIntersection (G i) n) :
    HasTrivialIntersection (∀ i, G i) n := by
  intro H solvable
  let projection (i : ι) : (∀ j, G j) →* G i :=
    { toFun := fun g => g i
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have projected (i : ι) (t : Fin n) :
      Group.IsSolvable ((H t).map (projection i)) := by
    have := solvable t
    exact Group.isSolvable_of_surjective ((projection i).subgroupMap_surjective (H t))
  choose conjugator trivial using fun i =>
    factors i (fun t => (H t).map (projection i)) (projected i)
  refine ⟨fun t i => conjugator i t, ?_⟩
  intro g membership
  funext i
  apply trivial i (g i)
  intro t
  exact ⟨_, membership t, rfl⟩

/-- Each factor inherits the bound by embedding its subgroups in one coordinate. -/
theorem factor_of_pi {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] {n : ℕ}
    (product : HasTrivialIntersection (∀ i, G i) n) (i : ι) :
    HasTrivialIntersection (G i) n := by
  classical
  intro H solvable
  let insertFactor := MonoidHom.mulSingle G i
  have projected (t : Fin n) : Group.IsSolvable ((H t).map insertFactor) := by
    have := solvable t
    exact Group.isSolvable_of_surjective (insertFactor.subgroupMap_surjective (H t))
  obtain ⟨x, trivial⟩ := product (fun t => (H t).map insertFactor) projected
  refine ⟨fun t => x t i, ?_⟩
  intro g membership
  have equal : insertFactor g = 1 := by
    apply trivial
    intro t
    refine ⟨x t i * g * (x t i)⁻¹, membership t, ?_⟩
    funext j
    by_cases h : j = i
    · subst j
      simp [insertFactor]
    · simp [insertFactor, Pi.mulSingle_eq_of_ne h]
  have coordinate := congrFun equal i
  simpa [insertFactor] using coordinate

theorem pi_iff {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] {n : ℕ} :
    HasTrivialIntersection (∀ i, G i) n ↔ ∀ i, HasTrivialIntersection (G i) n :=
  ⟨factor_of_pi, of_pi⟩

/-- A solvable normal subgroup belongs to every conjugate of itself. -/
theorem solvable_normal_eq_bot {G : Type*} [Group G] {n : ℕ}
    (regular : HasTrivialIntersection G n) (N : Subgroup G) (normal : N.Normal)
    (solvable : Group.IsSolvable N) : N = ⊥ := by
  obtain ⟨x, hx⟩ := regular (fun _ => N) (fun _ => solvable)
  apply le_bot_iff.mp
  intro g hg
  exact Subgroup.mem_bot.mpr (hx g (fun i => normal.conj_mem g hg (x i)))

/-- The product equivalence applied to the tuple length in the frozen question. -/
theorem five_of_pi {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    (factors : ∀ i, HasTrivialIntersection (G i) 5) :
    ∀ H : Fin 5 → Subgroup (∀ i, G i), (∀ t, Group.IsSolvable (H t)) →
      ∃ x : Fin 5 → (∀ i, G i), ∀ g : (∀ i, G i),
        (∀ t, x t * g * (x t)⁻¹ ∈ H t) → g = 1 :=
  of_pi factors

end FiveSolvableConjugates

#print axioms FiveSolvableConjugates.pi_iff
#print axioms FiveSolvableConjugates.solvable_normal_eq_bot
