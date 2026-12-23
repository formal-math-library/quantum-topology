/-
Tests for the fundamental group of a graph of groups.
-/
import Canon.Lemmas.Links3.BassSerre.ChangeTree
import Canon.Lemmas.Links3.BassSerre.VertexGroup
import Canon.Published3.BassSerre.FundamentalGroup
import Mathlib.GroupTheory.HNNExtension
import Mathlib.GroupTheory.PushoutI

/-!
# Tests for the fundamental group of a graph of groups

* `existsUnique_hom`: the universal property.
* `vertexGroup_embeds`: the groups of the vertices embed, for a maximal tree.
* `independent_of_tree`: up to isomorphism the group does not depend on the maximal tree.
* `exists_hnn`: one vertex and one loop give the HNN extension.
* `exists_amalgam`: two vertices joined by one edge give the amalgamated free product.
* `exists_freeGroup`: trivial groups give the free group on the edges outside the tree, the
  fundamental group of the graph.
* `relations_rose`: the relations for one vertex and one loop with trivial groups.
-/

namespace Published3.BassSerre.FundamentalGroupSanity

universe u

open Function

/-- The universal property: a homomorphism from the fundamental group is given by homomorphisms from
the vertex groups and the images of the letters, subject to the relations. -/
theorem existsUnique_hom {Γ : BassSerre.GraphOfGroups.{u}} {T : Set Γ.E} {H : Type*} [Group H]
    (f : ∀ v, Γ.vertexGroup v →* H) (t : Γ.E → H)
    (h : ∀ e c, t e * f (Γ.head e) (Γ.ω e c) * (t e)⁻¹ = f (Γ.tail e) (Γ.α e c))
    (hT : ∀ e ∈ T, t e = 1) :
    ∃! φ : FundamentalGroup Γ T →* H,
      (∀ v g, φ (ofVertex T v g) = f v g) ∧
      ∀ e, φ (stableLetter T (e, true)) = t e ∧ φ (stableLetter T (e, false)) = (t e)⁻¹ := by
  refine ⟨lift f t h hT, ⟨fun v g => lift_ofVertex .., fun e => ⟨lift_stableLetter .., ?_⟩⟩,
    fun ψ hψ => hom_ext (fun v g => ?_) fun e => ?_⟩
  · rw [stableLetter_false, map_inv, lift_stableLetter]
  · rw [hψ.1, lift_ofVertex]
  · rw [(hψ.2 e).1, lift_stableLetter]

/-- The groups of the vertices embed in the fundamental group relative to a maximal tree. -/
theorem vertexGroup_embeds {Γ : BassSerre.GraphOfGroups.{u}} {T : Set Γ.E}
    (hT : IsMaximalTree Γ.tail Γ.head T) (v : Γ.V) : Injective (ofVertex T v) :=
  ofVertex_injective hT v

/-- The fundamental groups relative to two maximal trees are isomorphic, by an isomorphism that
takes the group of each vertex to a conjugate. -/
theorem independent_of_tree {Γ : BassSerre.GraphOfGroups.{u}} {T T' : Set Γ.E}
    (hT : IsMaximalTree Γ.tail Γ.head T) (hT' : IsMaximalTree Γ.tail Γ.head T') :
    ∃ (F : FundamentalGroup Γ T ≃* FundamentalGroup Γ T') (p : Γ.V → FundamentalGroup Γ T'),
      ∀ v g, F (ofVertex T v g) = p v * ofVertex T' v g * (p v)⁻¹ :=
  exists_changeTree hT hT'

section HNN

variable {G C : Type u} [Group G] [Group C] {φ ψ : C →* G} (hφ : Injective φ) (hψ : Injective ψ)

/-- The graph of groups with one vertex, with the group `G`, and one loop, with the group `C`. -/
abbrev loop : BassSerre.GraphOfGroups.{u} where
  V := PUnit
  E := PUnit
  tail _ := ⟨⟩
  head _ := ⟨⟩
  nonempty := ⟨⟨⟩⟩
  connected _ _ := .refl
  vertexGroup _ := G
  edgeGroup _ := C
  α _ := φ
  ω _ := ψ
  α_injective _ := hφ
  ω_injective _ := hψ

/-- One vertex and one loop give the HNN extension. -/
theorem exists_hnn :
    let e : ψ.range ≃* φ.range := (MonoidHom.ofInjective hψ).symm.trans (MonoidHom.ofInjective hφ)
    ∃ F : FundamentalGroup (loop hφ hψ) ∅ ≃* HNNExtension G ψ.range φ.range e,
      (∀ g : G, F (ofVertex (Γ := loop hφ hψ) ∅ ⟨⟩ g) = HNNExtension.of g) ∧
      F (stableLetter (Γ := loop hφ hψ) ∅ (⟨⟩, true)) = HNNExtension.t := by
  intro e
  have he : ∀ c, (e ⟨ψ c, c, rfl⟩ : G) = φ c := fun c => by
    have : (MonoidHom.ofInjective hψ).symm ⟨ψ c, c, rfl⟩ = c :=
      (MonoidHom.ofInjective hψ).symm_apply_eq.2 rfl
    simp only [e, MulEquiv.trans_apply, this]
    rfl
  let A : FundamentalGroup (loop hφ hψ) ∅ →* HNNExtension G ψ.range φ.range e :=
    lift (Γ := loop hφ hψ) (fun _ => HNNExtension.of) (fun _ => HNNExtension.t)
      (fun _ c => by
        rw [mul_inv_eq_iff_eq_mul]
        exact (HNNExtension.t_mul_of (φ := e) ⟨ψ c, c, rfl⟩).trans (by rw [he]))
      (fun _ h => h.elim)
  let B : HNNExtension G ψ.range φ.range e →* FundamentalGroup (loop hφ hψ) ∅ :=
    HNNExtension.lift (ofVertex (Γ := loop hφ hψ) ∅ ⟨⟩)
      (stableLetter (Γ := loop hφ hψ) ∅ (⟨⟩, true)) (by
        rintro ⟨_, c, rfl⟩
        rw [he, ← mul_inv_eq_iff_eq_mul]
        exact stableLetter_mul (Γ := loop hφ hψ) ∅ ⟨⟩ c)
  have hA : ∀ g : G, A (ofVertex (Γ := loop hφ hψ) ∅ ⟨⟩ g) = HNNExtension.of g :=
    fun g => lift_ofVertex (Γ := loop hφ hψ) _ _ _ _ ⟨⟩ g
  have hA' : A (stableLetter (Γ := loop hφ hψ) ∅ (⟨⟩, true)) = HNNExtension.t :=
    lift_stableLetter (Γ := loop hφ hψ) _ _ _ _ ⟨⟩
  have hB : ∀ g : G, B (HNNExtension.of g) = ofVertex (Γ := loop hφ hψ) ∅ ⟨⟩ g :=
    fun g => HNNExtension.lift_of _ _ _ g
  have hB' : B HNNExtension.t = stableLetter (Γ := loop hφ hψ) ∅ (⟨⟩, true) :=
    HNNExtension.lift_t _ _ _
  refine ⟨MonoidHom.toMulEquiv A B (hom_ext (fun v g => ?_) fun e => ?_)
    (HNNExtension.hom_ext (MonoidHom.ext fun g => ?_) ?_), hA, hA'⟩
  · exact (congrArg B (hA g)).trans (hB g)
  · exact (congrArg B hA').trans hB'
  · exact (congrArg A (hB g)).trans (hA g)
  · exact (congrArg A hB').trans hA'

end HNN

section Amalgam

variable {C : Type} [Group C] {G : Bool → Type} [∀ b, Group (G b)] {φ : ∀ b, C →* G b}
  (hφ : ∀ b, Injective (φ b))

/-- The graph of groups `G true ← C → G false` with two vertices and one edge. -/
abbrev segment : BassSerre.GraphOfGroups.{0} where
  V := Bool
  E := Unit
  tail _ := true
  head _ := false
  nonempty := ⟨true⟩
  connected := by
    rintro (_ | _) (_ | _)
    · exact .refl
    · exact .single ⟨(), .inr ⟨rfl, rfl⟩⟩
    · exact .single ⟨(), .inl ⟨rfl, rfl⟩⟩
    · exact .refl
  vertexGroup := G
  edgeGroup _ := C
  α _ := φ true
  ω _ := φ false
  α_injective _ := hφ true
  ω_injective _ := hφ false

/-- Two vertices joined by one edge, which is the maximal tree, give the amalgamated free
product. -/
theorem exists_amalgam :
    ∃ F : FundamentalGroup (segment hφ) Set.univ ≃* Monoid.PushoutI φ,
      ∀ (b : Bool) (g : G b),
        F (ofVertex (Γ := segment hφ) Set.univ b g) = Monoid.PushoutI.of b g := by
  let A : FundamentalGroup (segment hφ) Set.univ →* Monoid.PushoutI φ :=
    lift (Γ := segment hφ) (fun b => Monoid.PushoutI.of b) (fun _ => 1)
      (fun _ c => by
        rw [one_mul, inv_one, mul_one]
        exact (Monoid.PushoutI.of_apply_eq_base φ false c).trans
          (Monoid.PushoutI.of_apply_eq_base φ true c).symm)
      (fun _ _ => rfl)
  have h1 : stableLetter (Γ := segment hφ) Set.univ ((), true) = 1 :=
    stableLetter_of_mem (Γ := segment hφ) Set.univ (Set.mem_univ _) true
  have h2 : ∀ c, ofVertex (Γ := segment hφ) Set.univ false (φ false c) =
      ofVertex (Γ := segment hφ) Set.univ true (φ true c) := fun c => by
    have := stableLetter_mul (Γ := segment hφ) Set.univ () c
    rwa [h1, one_mul, inv_one, mul_one] at this
  let B : Monoid.PushoutI φ →* FundamentalGroup (segment hφ) Set.univ :=
    Monoid.PushoutI.lift (fun b => ofVertex (Γ := segment hφ) Set.univ b)
      ((ofVertex (Γ := segment hφ) Set.univ true).comp (φ true)) (by
        rintro (_ | _)
        · exact MonoidHom.ext h2
        · rfl)
  have hA : ∀ (b : Bool) (g : G b), A (ofVertex (Γ := segment hφ) Set.univ b g) =
      Monoid.PushoutI.of b g := fun b g => lift_ofVertex (Γ := segment hφ) _ _ _ _ b g
  have hB : ∀ (b : Bool) (g : G b), B (Monoid.PushoutI.of b g) =
      ofVertex (Γ := segment hφ) Set.univ b g := fun b g => Monoid.PushoutI.lift_of _ _ _ g
  refine ⟨MonoidHom.toMulEquiv A B (hom_ext (fun b g => ?_) fun e => ?_)
    (Monoid.PushoutI.hom_ext_nonempty fun b => MonoidHom.ext fun g => ?_), hA⟩
  · exact (congrArg B (hA b g)).trans (hB b g)
  · exact (congrArg (B ∘ A) h1).trans ((map_one (B.comp A)).trans h1.symm)
  · exact (congrArg A (hB b g)).trans (hA b g)

end Amalgam

/-- If all vertex groups are trivial, the fundamental group is free on the edges outside the
tree. -/
theorem exists_freeGroup (Γ : BassSerre.GraphOfGroups.{u}) (T : Set Γ.E)
    [∀ v, Subsingleton (Γ.vertexGroup v)] :
    ∃ F : FundamentalGroup Γ T ≃* FreeGroup {e // e ∉ T},
      ∀ e : {e // e ∉ T}, F (stableLetter T (e, true)) = FreeGroup.of e := by
  classical
  let A : FundamentalGroup Γ T →* FreeGroup {e // e ∉ T} :=
    lift (fun _ => 1) (fun e => if h : e ∈ T then 1 else FreeGroup.of ⟨e, h⟩) (fun e c => by simp)
      (fun e h => dif_pos h)
  let B : FreeGroup {e // e ∉ T} →* FundamentalGroup Γ T :=
    FreeGroup.lift fun e => stableLetter T (e, true)
  have hA : ∀ e : {e // e ∉ T}, A (stableLetter T (e, true)) = FreeGroup.of e := fun e =>
    (lift_stableLetter ..).trans (dif_neg e.2)
  refine ⟨MonoidHom.toMulEquiv A B (hom_ext (fun v g => ?_) fun e => ?_)
    (FreeGroup.ext_hom _ _ fun e => ?_), hA⟩
  · rw [Subsingleton.elim g 1, map_one, map_one, map_one]
  · by_cases he : e ∈ T
    · rw [stableLetter_of_mem T he, map_one, map_one]
    · exact (congrArg B (hA ⟨e, he⟩)).trans (FreeGroup.lift_apply_of ..)
  · exact (congrArg A (FreeGroup.lift_apply_of ..)).trans (hA e)

/-- One vertex and one loop, with trivial groups. -/
abbrev rose : BassSerre.GraphOfGroups.{0} where
  V := Unit
  E := Unit
  tail _ := ()
  head _ := ()
  nonempty := ⟨()⟩
  connected _ _ := .refl
  vertexGroup _ := Unit
  edgeGroup _ := Unit
  α _ := 1
  ω _ := 1
  α_injective _ _ _ _ := rfl
  ω_injective _ _ _ _ := rfl

/-- The relations for one loop `t` and trivial groups, with the unit `x` of the vertex group:
`x x = x`, `t x t⁻¹ = x`, and `t = 1` if the loop is put in `T`. -/
theorem relations_rose :
    let x : FreeGroup ((Σ _ : Unit, Unit) ⊕ Unit) := .of (.inl ⟨(), ()⟩)
    let t : FreeGroup ((Σ _ : Unit, Unit) ⊕ Unit) := .of (.inr ())
    relations rose ∅ = {x * x * x⁻¹, t * x * t⁻¹ * x⁻¹} ∧
      relations rose Set.univ = {x * x * x⁻¹, t * x * t⁻¹ * x⁻¹, t} := by
  intro x t
  constructor
  · ext r
    constructor
    · rintro ((⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, h, -⟩)
      exacts [.inl rfl, .inr rfl, h.elim]
    · rintro (rfl | rfl)
      exacts [.inl (.inl ⟨(), (), (), rfl⟩), .inl (.inr ⟨(), (), rfl⟩)]
  · ext r
    constructor
    · rintro ((⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, -, rfl⟩)
      exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl)]
    · rintro (rfl | rfl | rfl)
      exacts [.inl (.inl ⟨(), (), (), rfl⟩), .inl (.inr ⟨(), (), rfl⟩), .inr ⟨(), trivial, rfl⟩]

end Published3.BassSerre.FundamentalGroupSanity
