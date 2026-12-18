import Target
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Tactic.Group

namespace FiveConjugatesProduct

def Property (G : Type*) [Group G] : Prop :=
  ∀ H : Fin 5 → Subgroup G, (∀ j, Group.IsSolvable (H j)) →
    ∃ x : Fin 5 → G, ∀ g : G, (∀ j, x j * g * (x j)⁻¹ ∈ H j) → g = 1

private def coordinate {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    (i : ι) : (∀ j, G j) →* G i where
  toFun f := f i
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem solvable_map {A B : Type*} [Group A] [Group B] (f : A →* B)
    (H : Subgroup A) (hH : Group.IsSolvable H) : Group.IsSolvable (H.map f) := by
  let _ : Group.IsSolvable H := hH
  let onto : H →* H.map f :=
    (f.comp H.subtype).codRestrict _ fun g => ⟨g, g.property, rfl⟩
  apply Group.isSolvable_of_surjective (f := onto)
  rintro ⟨b, a, ha, rfl⟩
  exact ⟨⟨a, ha⟩, rfl⟩

/-- The five-conjugates property passes to products by projecting the given
subgroups and choosing all conjugating coordinates independently. -/
theorem of_factors {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    (hG : ∀ i, Property (G i)) : Property (∀ i, G i) := by
  classical
  intro H hH
  have hcoord (i : ι) :
      ∃ x : Fin 5 → G i, ∀ g : G i,
        (∀ j, x j * g * (x j)⁻¹ ∈ (H j).map (coordinate i)) → g = 1 :=
    hG i _ fun j => solvable_map (coordinate i) (H j) (hH j)
  choose y hy using hcoord
  refine ⟨fun j i => y i j, ?_⟩
  intro g hg
  funext i
  apply hy i (g i)
  intro j
  exact ⟨(fun j' i' => y i' j') j * g * ((fun j' i' => y i' j') j)⁻¹, hg j, rfl⟩

/-- Any factor of a product with the five-conjugates property has the property. -/
theorem of_product {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    (hG : Property (∀ i, G i)) (i : ι) : Property (G i) := by
  classical
  intro H hH
  let embed : G i →* ∀ j, G j := MonoidHom.mulSingle G i
  obtain ⟨x, hx⟩ := hG (fun j => (H j).map embed) fun j =>
    solvable_map embed (H j) (hH j)
  refine ⟨fun j => x j i, ?_⟩
  intro g hg
  have hmem (j : Fin 5) : x j * embed g * (x j)⁻¹ ∈ (H j).map embed := by
    refine ⟨x j i * g * (x j i)⁻¹, hg j, ?_⟩
    funext k
    by_cases hk : k = i
    · subst k
      simp [embed]
    · simp [embed, Pi.mulSingle_eq_of_ne hk]
  have heq := congrFun (hx (embed g) hmem) i
  simpa [embed] using heq

theorem product_iff_factors {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] :
    Property (∀ i, G i) ↔ ∀ i, Property (G i) :=
  ⟨of_product, of_factors⟩

/-- Lifting successful conjugators from the quotient places the intersection
in the kernel. Further conjugation inside the kernel makes it trivial. -/
theorem of_surjection {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (hf : Function.Surjective f) (hQ : Property Q) (hK : Property f.ker) :
    Property G := by
  classical
  intro H hH
  obtain ⟨q, hq⟩ := hQ (fun i => (H i).map f) fun i => solvable_map f (H i) (hH i)
  choose a ha using fun i => hf (q i)
  let conj (i : Fin 5) : f.ker →* G :=
    (MulAut.conj (a i)).toMonoidHom.comp f.ker.subtype
  let J (i : Fin 5) : Subgroup f.ker := (H i).comap (conj i)
  have solvable (i : Fin 5) : Group.IsSolvable (J i) := by
    let _ : Group.IsSolvable (H i) := hH i
    let incl : J i →* H i :=
      ((conj i).comp (J i).subtype).codRestrict _ fun x => x.property
    apply Group.isSolvable_of_isSolvable_injective (f := incl)
    have hinj : Function.Injective (conj i) :=
      (MulAut.conj (a i)).injective.comp Subtype.val_injective
    intro x y hxy
    exact Subtype.val_injective (hinj (congrArg Subtype.val hxy))
  obtain ⟨y, hy⟩ := hK J solvable
  let x (i : Fin 5) : G := a i * (y i : G)
  have hx (i : Fin 5) : f (x i) = q i := by
    have hyi : f (y i : G) = 1 := (y i).property
    simp [x, ha i, hyi]
  refine ⟨x, ?_⟩
  intro g hg
  have hgker : f g = 1 := by
    apply hq
    intro i
    refine ⟨x i * g * (x i)⁻¹, hg i, ?_⟩
    simp [hx i]
  let z : f.ker := ⟨g, hgker⟩
  have hj (i : Fin 5) : y i * z * (y i)⁻¹ ∈ J i := by
    change a i * ((y i : G) * g * ((y i : G)⁻¹)) * (a i)⁻¹ ∈ H i
    have hword : a i * ((y i : G) * g * ((y i : G)⁻¹)) * (a i)⁻¹ =
        x i * g * (x i)⁻¹ := by
      dsimp [x]
      group
    exact hword ▸ hg i
  exact congrArg Subtype.val (hy z hj)

theorem of_normal_subgroup {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (hN : Property N) (hQ : Property (G ⧸ N)) : Property G :=
  of_surjection (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) hQ
    (QuotientGroup.ker_mk' N |>.symm ▸ hN)

theorem property_of_target (h : wishpool_target_prop) (G : Type)
    [Group G] [Finite G]
    (hradical : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) :
    Property G := h G hradical

end FiveConjugatesProduct
