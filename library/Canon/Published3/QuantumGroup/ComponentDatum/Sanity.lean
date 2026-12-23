/-
Tests for the Cartan datum of a connected component.
-/
import Canon.Published3.QuantumGroup.ComponentDatum
import Canon.QuantumGroup.Component.Sanity

/-!
# Tests for the Cartan datum of a connected component
-/

namespace Published3

namespace ComponentDatumSanity

open QuantumGroup CartanDatum

/-- The Dynkin diagram of the datum of a component is connected. -/
theorem card_component {I : Type*} (C : CartanDatum I) (κ : C.Component) :
    Nat.card (componentDatum C κ).Component = 1 := by
  obtain ⟨i₀, h₀⟩ := C.component_surjective κ
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => ?_⟩, ⟨(componentDatum C κ).component ⟨i₀, h₀⟩⟩⟩
  obtain ⟨⟨i, hi⟩, rfl⟩ := (componentDatum C κ).component_surjective a
  obtain ⟨⟨j, hj⟩, rfl⟩ := (componentDatum C κ).component_surjective b
  have h : Relation.ReflTransGen (fun a b => C.cartan a b ≠ 0) i j :=
    (ComponentSanity.component_eq_iff_reflTransGen C i j).1 (hi.trans hj.symm)
  induction h with
  | refl => rfl
  | @tail b c hb hbc ih =>
    have hb' : C.component b = κ := (component_eq_of_cartan_ne_zero hbc).trans hj
    exact (ih hb').trans (component_eq_of_cartan_ne_zero
      (C := componentDatum C κ) (i := ⟨b, hb'⟩) (j := ⟨c, hj⟩) hbc)

/-- The form `i · j = d i * a i j` of the datum of a component is the restriction of the form. -/
theorem pairing_componentDatum {I : Type*} (C : CartanDatum I) (κ : C.Component)
    (i j : {i : I // C.component i = κ}) : (componentDatum C κ).pairing i j = C.pairing i j :=
  rfl

/-- Vertices of different components have Cartan integer `0`, so that the Cartan matrix is the
matrix of the blocks of the components. -/
theorem cartan_eq {I : Type*} (C : CartanDatum I) (i j : I)
    [Decidable (C.component i = C.component j)] :
    C.cartan i j = if h : C.component i = C.component j then
      (componentDatum C (C.component j)).cartan ⟨i, h⟩ ⟨j, rfl⟩ else 0 := by
  split_ifs with h
  · rfl
  · exact cartan_eq_zero_of_component_ne h

/-- A sum over the vertices of a component is a sum over all vertices. -/
theorem sum_extend {I : Type*} [Fintype I] (C : CartanDatum I) [DecidableEq C.Component]
    (κ : C.Component) (β : {i : I // C.component i = κ} → ℤ) (f : I → ℤ) :
    ∑ i, (if h : C.component i = κ then β ⟨i, h⟩ else 0) * f i = ∑ i, β i * f i := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun i => C.component i = κ)),
    Finset.sum_subtype (p := fun i => C.component i = κ)
      (Finset.univ.filter fun i => C.component i = κ) (by simp)]
  · exact Finset.sum_congr rfl fun i _ => by rw [dif_pos i.2]
  · intro i _ hi
    rw [dif_neg (by simpa using hi), zero_mul]

/-- The components of a datum of finite type are of finite type. -/
theorem isFiniteType_componentDatum {I : Type*} [Fintype I] (C : CartanDatum I)
    [DecidableEq C.Component] (hC : C.IsFiniteType) (κ : C.Component) :
    (componentDatum C κ).IsFiniteType := by
  intro β hβ
  have h := hC (fun i => if h : C.component i = κ then β ⟨i, h⟩ else 0) fun h0 => hβ (funext
    fun i => by simpa [i.2] using congrFun h0 i)
  have e : ∀ x : I, C.toWeight (fun i => if h : C.component i = κ then β ⟨i, h⟩ else 0) x =
      ∑ i, β i * C.simpleRoot i x := fun x => by
    rw [toWeight, Finset.sum_apply]
    exact sum_extend C κ β fun i => C.simpleRoot i x
  rw [rootNorm, form, sum_extend] at h
  simp only [e] at h
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [toWeight, Finset.sum_apply]
  rfl

/-- Example: the component of the first index of the datum of `𝔰𝔩₃ × 𝔰𝔩₂` is that of `𝔰𝔩₃`, with
two vertices joined by a simple edge. -/
theorem cartan_sl3sl2 :
    (componentDatum ComponentSanity.sl3sl2 (ComponentSanity.sl3sl2.component 0)).cartan ⟨0, rfl⟩
      ⟨1, ComponentSanity.component_sl3sl2.1.symm⟩ = -1 :=
  rfl

/-- Example: the component of the last index of the datum of `𝔰𝔩₃ × 𝔰𝔩₂` has one vertex. -/
theorem card_sl3sl2 :
    Nat.card {i : Fin 3 // ComponentSanity.sl3sl2.component i =
      ComponentSanity.sl3sl2.component 2} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  have h := ComponentSanity.component_sl3sl2
  have key : ∀ i : Fin 3, ComponentSanity.sl3sl2.component i =
      ComponentSanity.sl3sl2.component 2 → i = 2 := by
    intro i hi
    fin_cases i
    · exact absurd hi h.2
    · exact absurd (h.1.trans hi) h.2
    · rfl
  exact ⟨⟨fun i j => Subtype.ext ((key _ i.2).trans (key _ j.2).symm)⟩, ⟨⟨2, rfl⟩⟩⟩

end ComponentDatumSanity

end Published3
