/-
Tests of the flips of the modular groupoid: the general rules, the square and its rotations, the
pentagon, and the sphere with three punctures.
-/
import Canon.QuantumTeichmuller.ModularFlip
import Canon.Lemmas.QuantumTeichmuller.FreeAction
import Canon.Lemmas.QuantumTeichmuller.ModularFlip
import Canon.Lemmas.QuantumTeichmuller.ModularCurve
import Canon.Lemmas.FareySet.FlipExistence
import Canon.Lemmas.FareySet.Holonomy
import Mathlib.CategoryTheory.Groupoid.Subgroupoid

/-!
# Tests of the flips of the modular groupoid

The first section gives the rules: a flip can be recognised on any pair of triangulations of
its class, identities and changes of the indexing are not flips, the inverse of a flip is a
flip, every edge that cuts a square can be flipped, a flip exchanges the two diagonals of a
square, and the flips generate the modular groupoid together with the changes of the indexing.

The running example is the square, with the trivial group and the two triangulations
`FareySet.Polygon.square true` and `FareySet.Polygon.square false`.  Its four mapping classes
are the rotations; the rotation by one vertex carries each triangulation to the other one with
the indices of the sides moved, so that the flip of the diagonal is also an automorphism of the
type of a triangulation.  The last sections are the pentagon relation and the flip of the Farey
triangulation of the sphere with three punctures, where the group is not trivial.
-/

namespace FareySet

namespace ModularFlipSanity

open CategoryTheory IdealTriangulation Polygon

/-! ### Rules -/

section Rules

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}
variable {T T' Tα : IdealTriangulation G p cusp ι} {a b : modularGroupoid G p cusp ι}

/-- Property. Whether a morphism is a flip can be read from any pair of triangulations in its
class: the second one, with its edges suitably re-indexed, is a diagonal exchange of the first.
Being a flip does not depend on the pair chosen modulo the mapping classes. -/
theorem isModularFlip_iff_of_isModularHom {f : a ⟶ b} (hf : T.IsModularHom T' f) :
    IsModularFlip f ↔ ∃ (α : ι) (π : Equiv.Perm ι), T.IsFlip (T'.reindex π) α := by
  constructor
  · rintro ⟨U, Uα, α, π, hα, hU⟩
    exact ⟨α, π⁻¹, hU.isFlip_of_isFlip hα hf⟩
  · rintro ⟨α, π, hα⟩
    refine ⟨T, T'.reindex π, α, π⁻¹, hα, ?_⟩
    rwa [reindex_reindex, mul_inv_cancel, reindex_one]

/-- Property. The pair of a diagonal exchange has a class, which is a flip, whatever the
indexing of the edges of the new triangulation: the notation `Γα` of the source specifies no
marking. -/
theorem exists_isModularFlip_of_isFlip {α : ι} (hα : T.IsFlip Tα α) (π : Equiv.Perm ι) :
    ∃ f : T.modularClass ⟶ (Tα.reindex π).modularClass,
      T.IsModularHom (Tα.reindex π) f ∧ IsModularFlip f := by
  obtain ⟨f, hf⟩ := exists_isModularHom T (Tα.reindex π)
  exact ⟨f, hf, T, Tα, α, π, hα, hf⟩

/-- Non-example. An identity is never a flip. -/
theorem not_isModularFlip_id (a : modularGroupoid G p cusp ι) : ¬ IsModularFlip (𝟙 a) := by
  rintro ⟨T, Tα, α, π, hα, hT⟩
  exact hα.ne_reindex π hT.eq_of_id

/-- Non-example. The class of a pair of triangulations with the same edges is never a flip: a
flip changes the set of edges. -/
theorem not_isModularFlip_of_forall_isEdge_iff {f : a ⟶ b} (hf : T.IsModularHom T' f)
    (h : ∀ s, T.IsEdge s ↔ T'.IsEdge s) : ¬ IsModularFlip f := by
  intro hflip
  obtain ⟨α, π, hα⟩ := (isModularFlip_iff_of_isModularHom hf).mp hflip
  exact hα.not_forall_isEdge_iff fun s => (h s).trans (isEdge_reindex_iff T' π s).symm

/-- Non-example. The class of the pair of a triangulation and the same triangulation with its
edges indexed in another way is never a flip.  The graph symmetries of the source are the
classes of this kind that are automorphisms. -/
theorem not_isModularFlip_of_reindex {f : a ⟶ b} (σ : Equiv.Perm ι)
    (hf : T.IsModularHom (T.reindex σ) f) : ¬ IsModularFlip f :=
  not_isModularFlip_of_forall_isEdge_iff hf fun s => (isEdge_reindex_iff T σ s).symm

/-- Property. The inverse of a flip is a flip: the class `|Γα, Γ|` of the source. -/
theorem isModularFlip_inv {f : a ⟶ b} (h : IsModularFlip f) : IsModularFlip (Groupoid.inv f) := by
  obtain ⟨T, Tα, α, π, hα, hT⟩ := h
  refine ⟨Tα.reindex π, T.reindex π, π.symm α, π⁻¹, (hα.reindex π).symm, ?_⟩
  rw [reindex_reindex, mul_inv_cancel, reindex_one]
  exact hT.inv

/-- Property. Flips exist at every edge that cuts a square.  If the edge of index `k` of `T` is
the diagonal `v₂v₄` of a square none of whose sides is a lift of it, there is a triangulation
with the other diagonal `v₁v₃` as its edge of index `k`, and the class of the pair of `T` and
this triangulation, its edges indexed in any way, is a flip. -/
theorem exists_isModularFlip_of_isLiftedSquare {k : ι} {v₁ v₂ v₃ v₄ : C}
    (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) (hk : T.label s(v₂, v₄) = some k)
    (h₁ : T.label s(v₁, v₂) ≠ some k) (h₂ : T.label s(v₂, v₃) ≠ some k)
    (h₃ : T.label s(v₃, v₄) ≠ some k) (h₄ : T.label s(v₄, v₁) ≠ some k) :
    ∃ Tα : IdealTriangulation G p cusp ι, Tα.label s(v₁, v₃) = some k ∧
      ∀ π : Equiv.Perm ι, ∃ f : T.modularClass ⟶ (Tα.reindex π).modularClass,
        T.IsModularHom (Tα.reindex π) f ∧ IsModularFlip f := by
  have := T.isFareyAction
  obtain ⟨Tα, hα, hl⟩ := hq.exists_isFlip hk h₁ h₂ h₃ h₄
  exact ⟨Tα, hl, exists_isModularFlip_of_isFlip hα⟩

/-- Property. A flip exchanges the diagonals of a square.  For every pair `(T, T')` in the class
of a flip there is a square `v₁v₂v₃v₄` of `T` cut by an edge `v₂v₄` which is a square of `T'`
cut by `v₁v₃`; the diagonal `v₂v₄` is not an edge of `T'`, the diagonal `v₁v₃` is not an edge of
`T`, and apart from the translates of these two diagonals by the fundamental group the two
triangulations have the same edges. -/
theorem exists_isLiftedSquare_of_isModularFlip {f : a ⟶ b} (h : IsModularFlip f)
    (hf : T.IsModularHom T' f) :
    ∃ v₁ v₂ v₃ v₄ : C, T.IsLiftedSquare v₁ v₂ v₃ v₄ ∧ T'.IsLiftedSquare v₂ v₃ v₄ v₁ ∧
      ¬ T'.IsEdge s(v₂, v₄) ∧ ¬ T.IsEdge s(v₁, v₃) ∧
      (∀ s, T.IsEdge s → T'.IsEdge s ∨ ∃ g : G, s = s(g • v₂, g • v₄)) ∧
      ∀ s, T'.IsEdge s → T.IsEdge s ∨ ∃ g : G, s = s(g • v₁, g • v₃) := by
  have := T.isFareyAction
  obtain ⟨α, π, hα⟩ := (isModularFlip_iff_of_isModularHom hf).mp h
  obtain ⟨s₀, hs₀⟩ := T.exists_label_eq α
  induction s₀ using Sym2.ind with
  | _ v₂ v₄ =>
    obtain ⟨v₁, v₃, hq, hq', hl⟩ := hα.exists_isLiftedSquare hs₀
    have hedge : ∀ s, (T'.reindex π).IsEdge s ↔ T'.IsEdge s := isEdge_reindex_iff T' π
    refine ⟨v₁, v₂, v₃, v₄, hq, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hq'
      exact ⟨a1, a2, (hedge _).mp a3, (hedge _).mp a4, (hedge _).mp a5, (hedge _).mp a6,
        (hedge _).mp a7⟩
    · intro he
      have h1 := hα.label_eq_none hs₀
      have h2 := (hedge _).mpr he
      unfold IsEdge at h2
      rw [h1] at h2
      exact Bool.false_ne_true h2
    · intro he
      have h1 := hα.symm.label_eq_none hl
      unfold IsEdge at he
      rw [h1] at he
      exact Bool.false_ne_true he
    · intro s hs
      by_cases hsα : T.label s = some α
      · exact Or.inr ((label_eq_some_iff_exists_smul hs₀ s).mp hsα)
      · exact Or.inl ((hedge s).mp (hα.isEdge_of_label_ne hs hsα))
    · intro s hs
      by_cases hsα : (T'.reindex π).label s = some α
      · exact Or.inr ((label_eq_some_iff_exists_smul hl s).mp hsα)
      · exact Or.inl (hα.symm.isEdge_of_label_ne ((hedge s).mpr hs) hsα)

/-- Property. The flips and the changes of the indexing generate the modular groupoid of a
surface with finitely many edges: the subgroupoid generated by the flips and by the classes of
the pairs of a triangulation and the same triangulation with its edges indexed in another way
is the whole groupoid.  In the source, where one indexing is fixed for each type, the flips and
the graph symmetries generate. -/
theorem generated_isModularFlip_eq_top [Finite ι] :
    Subgroupoid.generated (fun a b : modularGroupoid G p cusp ι =>
      {f : a ⟶ b | IsModularFlip f ∨ ∃ (T : IdealTriangulation G p cusp ι) (σ : Equiv.Perm ι),
        T.IsModularHom (T.reindex σ) f}) = ⊤ := by
  rw [eq_top_iff, Subgroupoid.le_iff]
  intro a b f _
  obtain ⟨T, T', hf⟩ := exists_isModularHom_of_hom f
  have := T.isFareyAction
  have key : ∀ U U' : IdealTriangulation G p cusp ι,
      Relation.ReflTransGen (fun U U' : IdealTriangulation G p cusp ι => ∃ i, U.IsFlip U' i) U U' →
      ∃ g : U.modularClass ⟶ U'.modularClass, U.IsModularHom U' g ∧
        g ∈ (Subgroupoid.generated (fun a b : modularGroupoid G p cusp ι =>
          {f : a ⟶ b | IsModularFlip f ∨ ∃ (T : IdealTriangulation G p cusp ι)
            (σ : Equiv.Perm ι), T.IsModularHom (T.reindex σ) f})).arrows _ _ := by
    intro U U' h
    induction h with
    | refl =>
      exact ⟨𝟙 _, isModularHom_id U, Subgroupoid.id_mem_of_nonempty_isotropy _ _
        ⟨𝟙 _, Subgroupoid.subset_generated _ _ _
          (Or.inr ⟨U, 1, by rw [reindex_one]; exact isModularHom_id U⟩)⟩⟩
    | @tail V W _ h2 ih =>
      obtain ⟨g₁, hg₁, hmem⟩ := ih
      obtain ⟨i, hi⟩ := h2
      obtain ⟨g₂, hg₂⟩ := exists_isModularHom V W
      exact ⟨g₁ ≫ g₂, hg₁.comp hg₂, Subgroupoid.mul _ hmem
        (Subgroupoid.subset_generated _ _ _ (Or.inl ⟨V, W, i, 1, hi, by rwa [reindex_one]⟩))⟩
  obtain ⟨α, hα⟩ := exists_reflTransGen_isFlip T T'
  obtain ⟨k₁, hk₁, hmem⟩ := key _ _ hα
  obtain ⟨rfl, rfl⟩ := hf.modularClass_eq
  rw [show f = k₁ ≫ Groupoid.inv k₁ ≫ f by
    rw [← Category.assoc, Groupoid.comp_inv, Category.id_comp]]
  refine Subgroupoid.mul _ hmem (Subgroupoid.subset_generated _ _ _
    (Or.inr ⟨T'.reindex α, α⁻¹, ?_⟩))
  rw [reindex_reindex, mul_inv_cancel, reindex_one]
  exact hk₁.inv.comp hf

end Rules

/-! ### The square -/

section Square

attribute [local instance] btwDecidable sbtwDecidable

/-- Example. The flip of the diagonal of the square: the class of the pair of its two
triangulations is a flip, whatever the indexing of the edges of the second one. -/
theorem exists_isModularFlip_square (σ : Equiv.Perm (Fin 5)) :
    ∃ f : (square true).modularClass ⟶ ((square false).reindex σ).modularClass,
      (square true).IsModularHom ((square false).reindex σ) f ∧ IsModularFlip f :=
  exists_isModularFlip_of_isFlip square_isFlip σ

/-- Value. The source's form, with one marked type.  The automorphisms of the type of a
triangulation of the square are the classes of the pairs of the triangulation and its images
under the four rotations; the flips among them are the two given by the rotations by one
vertex, forwards and backwards, which carry the diagonal to the other diagonal. -/
theorem isModularFlip_square_end_iff
    (φ : orderNormalizer (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4))
    {f : (square true).modularClass ⟶ (square true).modularClass}
    (hf : (square true).IsModularHom (φ • square true) f) :
    IsModularFlip f ↔ (φ : Equiv.Perm (Fin 4)) 0 = 1 ∨ (φ : Equiv.Perm (Fin 4)) 0 = 3 := by
  have hφ := perm_apply_eq_add_of_btw (φ : Equiv.Perm (Fin 4)) φ.2.1
  have hinv : ∀ a : Fin 4,
      ((φ⁻¹ : orderNormalizer (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4)) :
        Equiv.Perm (Fin 4)) a = a - (φ : Equiv.Perm (Fin 4)) 0 := by
    intro a
    rw [InvMemClass.coe_inv, Equiv.Perm.inv_eq_iff_eq, hφ, sub_add_cancel]
  have hlabel : ∀ a b : Fin 4, (φ • square true).label s(a, b) =
      squareLabel true (a - (φ : Equiv.Perm (Fin 4)) 0) (b - (φ : Equiv.Perm (Fin 4)) 0) := by
    intro a b
    rw [smul_label, Sym2.map_mk, hinv, hinv, square_label]
  generalize (φ : Equiv.Perm (Fin 4)) 0 = k at hlabel
  constructor
  · intro hflip
    by_contra hk
    refine not_isModularFlip_of_forall_isEdge_iff hf (fun s => ?_) hflip
    induction s using Sym2.ind with
    | _ a b =>
      unfold IsEdge
      rw [hlabel, square_label]
      clear hlabel
      revert k a b
      decide
  · intro hk
    have hedge : ∀ s, (φ • square true).IsEdge s ↔ (square false).IsEdge s := by
      intro s
      induction s using Sym2.ind with
      | _ a b =>
        unfold IsEdge
        rw [hlabel, square_label]
        clear hlabel
        revert k a b
        decide
    obtain ⟨α, hα⟩ := exists_reindex_of_isEdge_iff hedge
    refine (isModularFlip_iff_of_isModularHom hf).mpr ⟨4, α⁻¹, ?_⟩
    rw [hα, reindex_reindex, mul_inv_cancel, reindex_one]
    exact square_isFlip

/-- Example. A flip may be an automorphism.  The rotation of the square by one vertex carries
the triangulation `square true` to the other triangulation with the indices of the sides moved
by one step, and the class of the pair of `square true` and this image is a flip from the type
of `square true` to itself. -/
theorem exists_isModularFlip_square_end :
    ∃ f : (square true).modularClass ⟶ (square true).modularClass,
      (square true).IsModularHom
        ((⟨finRotate 4, finRotate_mem_orderNormalizer⟩ :
          orderNormalizer (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4)) • square true) f ∧
        IsModularFlip f := by
  obtain ⟨f, hf⟩ := exists_isModularHom_smul_end (square true)
    ⟨finRotate 4, finRotate_mem_orderNormalizer⟩
  exact ⟨f, hf, (isModularFlip_square_end_iff _ hf).mpr (Or.inl (by decide))⟩

/-- Value. Being a flip is a property of the morphism, not of its two ends.  From the type of
`square true` to the type of `square false` there are a flip, the class of the pair of the two
triangulations, and a morphism that is not a flip, the class of the pair of `square true` and
`square true` with the indices of its sides moved by one step. -/
theorem exists_isModularFlip_and_not_square :
    (∃ f : (square true).modularClass ⟶ (square false).modularClass,
      (square true).IsModularHom (square false) f ∧ IsModularFlip f) ∧
    ∃ g : (square true).modularClass ⟶ (square false).modularClass,
      (square true).IsModularHom
        ((square true).reindex (Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2 * Equiv.swap 2 3)) g ∧
        ¬ IsModularFlip g := by
  constructor
  · obtain ⟨f, hf⟩ := exists_isModularHom (square true) (square false)
    exact ⟨f, hf, square true, square false, 4, 1, square_isFlip, by rwa [reindex_one]⟩
  · have h1 : (square true).reindex (Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2 * Equiv.swap 2 3) =
        (⟨finRotate 4, finRotate_mem_orderNormalizer⟩ :
          orderNormalizer (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4)) • square false :=
      (finRotate_smul_square false finRotate_mem_orderNormalizer).symm
    have hb : ((square true).reindex
        (Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2 * Equiv.swap 2 3)).modularClass =
        (square false).modularClass := by
      rw [h1]
      exact modularClass_smul _ _
    obtain ⟨g, hg⟩ := exists_isModularHom_of_modularClass_eq rfl hb
    exact ⟨g, hg, not_isModularFlip_of_reindex _ hg⟩

end Square

/-! ### The pentagon -/

section Pentagon

/-- Value. The pentagon relation of the source in the modular groupoid of the pentagon.  Five
successive diagonal exchanges, alternately in the diagonals of index `5` and `6`, lead from the
triangulation by the two diagonals from the vertex `v` through those from `v + 3`, `v + 1`,
`v + 4` and `v + 2` back to the diagonals from `v`, with the indices `5` and `6` exchanged.  The
classes of the five pairs, the last one with the two indices exchanged back, are flips, and
they compose to an identity. -/
theorem pentagon_isModularFlip_comp (v : Fin 5)
    {a₁ a₂ a₃ a₄ :
      modularGroupoid (⊥ : Subgroup (Equiv.Perm (Fin 5)))
        (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) (Fin 7))
        (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) (Fin 7)) (Fin 7)}
    {f₁ : (pentagon v true).modularClass ⟶ a₁} {f₂ : a₁ ⟶ a₂} {f₃ : a₂ ⟶ a₃} {f₄ : a₃ ⟶ a₄}
    {f₅ : a₄ ⟶ (pentagon v true).modularClass}
    (h₁ : (pentagon v true).IsModularHom (pentagon (v + 3) false) f₁)
    (h₂ : (pentagon (v + 3) false).IsModularHom (pentagon (v + 1) true) f₂)
    (h₃ : (pentagon (v + 1) true).IsModularHom (pentagon (v + 4) false) f₃)
    (h₄ : (pentagon (v + 4) false).IsModularHom (pentagon (v + 2) true) f₄)
    (h₅ : (pentagon (v + 2) true).IsModularHom
      ((pentagon v false).reindex (Equiv.swap 5 6)) f₅) :
    (IsModularFlip f₁ ∧ IsModularFlip f₂ ∧ IsModularFlip f₃ ∧ IsModularFlip f₄ ∧
      IsModularFlip f₅) ∧ f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ = 𝟙 (pentagon v true).modularClass := by
  have e1 : ∀ w : Fin 5, w + 3 + 3 = w + 1 := by decide
  have e2 : ∀ w : Fin 5, w + 1 + 3 = w + 4 := by decide
  have e3 : ∀ w : Fin 5, w + 4 + 3 = w + 2 := by decide
  have e4 : ∀ w : Fin 5, w + 2 + 3 = w := by decide
  have k₁ := pentagon_isFlip v true
  have k₂ := pentagon_isFlip (v + 3) false
  have k₃ := pentagon_isFlip (v + 1) true
  have k₄ := pentagon_isFlip (v + 4) false
  have k₅ := pentagon_isFlip (v + 2) true
  rw [e1] at k₂
  rw [e2] at k₃
  rw [e3] at k₄
  rw [e4] at k₅
  refine ⟨⟨⟨_, _, _, 1, k₁, by rwa [reindex_one]⟩, ⟨_, _, _, 1, k₂, by rwa [reindex_one]⟩,
    ⟨_, _, _, 1, k₃, by rwa [reindex_one]⟩, ⟨_, _, _, 1, k₄, by rwa [reindex_one]⟩,
    ⟨_, _, _, _, k₅, h₅⟩⟩, ?_⟩
  rw [pentagon_reindex_swap v false] at h₅
  exact (h₁.comp (h₂.comp (h₃.comp (h₄.comp h₅)))).unique_of_not_torus
    (fun h => by simpa using h.1) (isModularHom_id _)

end Pentagon

/-! ### The sphere with three punctures -/

section Punctured

open Modular

/-- Example. On the sphere with three punctures, where the fundamental group is not trivial,
the Farey triangulation has a diagonal exchange at its edge of index `0`, whose new edge joins
the cusps `∞` and `1/2`.  Whatever the indexing of the edges of the new triangulation, the
class of the pair is a flip, and it joins two different objects: the new edge joins a puncture
to itself. -/
theorem exists_isModularFlip_thricePuncturedSphere :
    ∃ T' : ModelTriangulation sanov Cusp (Fin 3), T'.label s(infty, ofRat (1 / 2)) = some 0 ∧
      ∀ σ : Equiv.Perm (Fin 3),
        (T'.reindex σ).modularClass ≠ thricePuncturedSphere.modularClass ∧
        ∃ f : thricePuncturedSphere.modularClass ⟶ (T'.reindex σ).modularClass,
          thricePuncturedSphere.IsModularHom (T'.reindex σ) f ∧ IsModularFlip f := by
  obtain ⟨T', hT', hl⟩ := exists_isFlip_thricePuncturedSphere
  exact ⟨T', hl, fun σ => ⟨modularClass_reindex_ne_of_isFlip hT' σ,
    exists_isModularFlip_of_isFlip hT' σ⟩⟩

end Punctured

end ModularFlipSanity

end FareySet
