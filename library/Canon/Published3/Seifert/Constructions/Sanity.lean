import Canon.Manifold3.Models.SeifertSolidTorus
import Canon.Published3.Seifert.CircleAction.Sanity
import Canon.Published3.Seifert.Constructions
import Canon.Published3.Seifert.VerticalTorus.Sanity

/-!
# Tests for constructions with Seifert fibrations

* Every Seifert fibration comes from its fibres and their neighbourhoods; examples are the fibred
  solid tori and the fibrations of the 3-sphere.  The partition into points has no local models.
* The fibres of the complement of a union of fibres; examples are the complements of the torus
  knots and of the link `u v = 0` in the 3-sphere.  A single point cannot be removed.
-/

namespace Published3.Seifert.ConstructionsSanity

open Manifold3 Metric Set
open scoped Topology

variable {M : Type*} [TopologicalSpace M]

/-! ### Fibrations from local models -/

/-- The fibres of a Seifert fibration have local models, and give the fibration back. -/
theorem exists_ofLocalModels_eq (S : SeifertFibration M) :
    ∃ h, ofLocalModels S.isOrientableManifold S.fibres h = S :=
  ⟨S.exists_fibredSolidTorus, rfl⟩

/-- The solid torus is Seifert fibred by the fibres of each type `(p, q)`, `p` and `q` coprime and
`q ≠ 0`; the core is one of them. -/
theorem exists_ofLocalModels_solidTorus {p q : ℤ} (hpq : IsCoprime p q) (hq : q ≠ 0) :
    ∃ h, {x | (x.1 : ℂ) = 0} ∈
      (ofLocalModels isOrientableManifold_solidTorus (fibredSolidTorus p q) h).fibres.classes := by
  refine ⟨fun _ _ => ⟨univ, p, q, Homeomorph.Set.univ _, Filter.univ_mem, fun d _ _ =>
    subset_univ d, hpq, hq, rfl⟩, (⟨0, by simp⟩, 1), Set.ext fun y => ?_⟩
  exact (fibredSolidTorus_rel_core hq 1 y).symm.trans
    ⟨(fibredSolidTorus p q).symm, (fibredSolidTorus p q).symm⟩

/-- The orbits of type `(a, b)` of the 3-sphere have local models, also around the two orbits of
multiplicity `|a|` and `|b|`, and give the fibration of type `(a, b)`. -/
theorem exists_ofLocalModels_sphere {a b : ℤ} (hab : IsCoprime a b) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ h, ofLocalModels isOrientableManifold_sphere (sphereFibres a b) h =
      sphereFibration a b hab ha hb :=
  ⟨(sphereFibration a b hab ha hb).exists_fibredSolidTorus, rfl⟩

/-- The partition of a non-empty 3-manifold into its points has no local models: the fibres of a
Seifert fibration are circles. -/
theorem not_hasLocalModels_bot [Nonempty M] (hM : IsOrientableManifold M) :
    ¬ HasLocalModels (⊥ : Setoid M) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨g⟩ := (ofLocalModels hM ⊥ h).isCircle {x} ⟨x, rfl⟩
  have := g.symm.injective.subsingleton
  have h : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg _ (Subsingleton.elim _ _)
  norm_num at h

/-! ### Complements of unions of fibres -/

/-- The fibres of the complement of a closed union of fibres are the fibres of the manifold outside
this union. -/
theorem mem_classes_restrictCompl_iff (S : SeifertFibration M) {K : Set M} (hK : IsClosed K)
    (hS : IsVertical S K) (c : Set ↥Kᶜ) :
    c ∈ (restrictCompl S K hK hS).fibres.classes ↔ Subtype.val '' c ∈ S.fibres.classes := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x, Set.ext fun y => ⟨?_, fun hy => ⟨⟨y, fun hyK => ?_⟩, hy, rfl⟩⟩⟩
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · exact x.2 (hS y hyK x hy)
  · rintro ⟨x, hx⟩
    obtain ⟨z, hz, rfl⟩ := hx.ge (S.fibres.refl x)
    refine ⟨z, Set.ext fun y => ?_⟩
    rw [← Subtype.val_injective.mem_set_image, hx]
    rfl

/-- The restriction is the one that the library uses for the complement of a fibre. -/
theorem restrictCompl_eq (S : SeifertFibration M) {K : Set M} (hK : IsClosed K)
    (hS : IsVertical S K) : restrictCompl S K hK hS = S.restrictCompl K hK hS :=
  rfl

/-- The complement of the torus knot `T(b, a)` in the 3-sphere is Seifert fibred, and the circles
`u = 0` and `v = 0` are fibres of it. -/
theorem exists_restrictCompl_torusKnot {a b : ℤ} (hab : IsCoprime a b) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : Int.gcd b a = 1) :
    ∃ h₁ h₂,
      {x | x.1.1 0 = 0 ∧ x.1.1 1 = 0} ∈ (restrictCompl (sphereFibration a b hab ha hb)
        (Knot.torusKnot b a h).carrier h₁ h₂).fibres.classes ∧
      {x | x.1.1 2 = 0 ∧ x.1.1 3 = 0} ∈ (restrictCompl (sphereFibration a b hab ha hb)
        (Knot.torusKnot b a h).carrier h₁ h₂).fibres.classes := by
  set S := sphereFibration a b hab ha hb
  set K := (Knot.torusKnot b a h).carrier with hKdef
  have hK : K ∈ S.fibres.classes := CircleActionSanity.carrier_torusKnot_mem_classes hab ha hb h
  have h₁ : IsClosed K := by
    obtain ⟨x, hx⟩ := hK
    exact hx ▸ S.isClosed_fibre x
  have h₂ : IsVertical S K :=
    isVertical_iff_exists_sUnion.2 ⟨{K}, singleton_subset_iff.2 hK, (sUnion_singleton K).symm⟩
  have hP : Knot.torusKnot b a h 0 0 ∈ K := mem_iUnion_of_mem 0 (mem_range_self _)
  have hA : ∀ A ∈ S.fibres.classes, Knot.torusKnot b a h 0 0 ∉ A →
      Subtype.val ⁻¹' A ∈ (restrictCompl S K h₁ h₂).fibres.classes := by
    intro A hA hPA
    refine (mem_classes_restrictCompl_iff S h₁ h₂ _).2 ?_
    rwa [Subtype.image_preimage_coe, inter_eq_right.2]
    exact fun y hy hyK => hPA (Setoid.eq_of_mem_classes hA hy hK hyK ▸ hP)
  obtain ⟨hu, hv⟩ := CircleActionSanity.axes_mem_classes hab ha hb
  refine ⟨h₁, h₂, hA _ hu ?_, hA _ hv ?_⟩ <;> simp [Knot.coe_torusKnot, Knot.torusPoint]

/-- Several fibres can be removed at once: the complement of the link `u v = 0` in the 3-sphere is
Seifert fibred by the other orbits of type `(a, b)`. -/
theorem exists_restrictCompl_axes {a b : ℤ} (hab : IsCoprime a b) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ h₁ h₂, (restrictCompl (sphereFibration a b hab ha hb)
      {x | (x.1 0 = 0 ∧ x.1 1 = 0) ∨ (x.1 2 = 0 ∧ x.1 3 = 0)} h₁ h₂).fibres =
        Setoid.comap Subtype.val (sphereFibres a b) := by
  obtain ⟨hu, hv⟩ := CircleActionSanity.axes_mem_classes hab ha hb
  refine ⟨?_, isVertical_iff_exists_sUnion.2 ⟨{_, _}, pair_subset hu hv, (sUnion_pair _ _).symm⟩,
    rfl⟩
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := And.intro hu hv
  have := (sphereFibration a b hab ha hb).isClosed_fibre
  exact (hx.symm ▸ this x : IsClosed {x | _ ∧ _}).union (hy.symm ▸ this y : IsClosed {x | _ ∧ _})

/-- The set that is removed has to be a union of fibres: when a single point is removed, the rest
of its fibre is no circle. -/
theorem not_exists_fibres_compl_singleton (S : SeifertFibration M) (x : M) :
    ¬ ∃ S' : SeifertFibration ↥({x}ᶜ : Set M), S'.fibres = Setoid.comap Subtype.val S.fibres := by
  rintro ⟨S', hS'⟩
  have := S.t2Space
  obtain ⟨g⟩ := S.nonempty_fibre_homeomorph x
  obtain ⟨y, hyx, hy⟩ : ∃ y, y ≠ x ∧ S.fibres y x := by
    by_contra! H
    have : Subsingleton {y | S.fibres y x} := ⟨fun a b => Subtype.ext
      ((not_imp_comm.1 (H a) (not_not.2 a.2)).trans (not_imp_comm.1 (H b) (not_not.2 b.2)).symm)⟩
    have := g.symm.injective.subsingleton
    have h : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg _ (Subsingleton.elim _ _)
    norm_num at h
  have hc := ((S'.isCompact_fibre ⟨y, hyx⟩).image continuous_subtype_val).isClosed
  have hsub : {y | S.fibres y x} ⊆ {x} ∪ Subtype.val '' {z | S'.fibres.r z ⟨y, hyx⟩} := fun z hz =>
    or_iff_not_imp_left.2 fun hzx => ⟨⟨z, hzx⟩, by
      rw [hS']
      exact S.fibres.trans hz (S.fibres.symm hy), rfl⟩
  obtain ⟨_, -, rfl, z, -, hz⟩ := isPreconnected_closed_iff.1 (S.isConnected_fibre x).2 _ _
    isClosed_singleton hc hsub ⟨x, S.fibres.refl x, rfl⟩ ⟨y, hy, ⟨y, hyx⟩, S'.fibres.refl _, rfl⟩
  exact z.2 hz

end Published3.Seifert.ConstructionsSanity
