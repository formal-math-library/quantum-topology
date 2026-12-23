import Canon.AlgebraicGeometry.RanSpace.FactorizationSpace

universe u

open CategoryTheory Limits Opposite MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Prestack AlgebraicGeometry.AffineScheme

noncomputable section

namespace RT.Witnesses.AlgebraicGeometry.RanSpace.FactorizationSpace

variable {X B : Scheme.{u}} (p : X ⟶ B) (U : X.Opens)

/-- The sub-prestack `Ran U ⊆ Ran X` for an open `U ⊆ X`: the points `x` of `Ran X` all of whose
members `a : S_red → X` land in `U`. -/
def ranOpenSub : Subfunctor (ran p) where
  obj _ := {x | ∀ a ∈ x.1, Set.range a.1 ⊆ (U : Set X)}
  map i x hx := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨s, rfl⟩
    exact hx a ha
      ⟨forgetToScheme.map (reduction.map i.unop.left) s, (Scheme.Hom.comp_apply _ _ s).symm⟩

/-- A union `x ∪ y` lies in `Ran U` iff `x` and `y` do. -/
theorem mem_ranOpenSub_union {S : (AffineOver B)ᵒᵖ} (x y : (ran p).obj S) :
    (ranUnion p).app S (x, y) ∈ (ranOpenSub p U).obj S ↔
      x ∈ (ranOpenSub p U).obj S ∧ y ∈ (ranOpenSub p U).obj S := by
  change (∀ a ∈ x.1 ∪ y.1, _) ↔ (∀ a ∈ x.1, _) ∧ (∀ a ∈ y.1, _)
  exact ⟨fun h => ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩,
    fun h a ha => ha.elim (h.1 a) (h.2 a)⟩

/-- The factorization structure of `Ran U`: the union of two disjoint points of `Ran U`. -/
def ranOpenStructure : FactorizationStructure p (ranOpenSub p U).ι where
  mul t₁ t₂ _ := ⟨(ranUnion p).app _ (t₁.1, t₂.1),
    (mem_ranOpenSub_union p U _ _).2 ⟨t₁.2, t₂.2⟩⟩
  π_mul _ _ _ := rfl
  mul_surjective t x y h ht := by
    have hm := (mem_ranOpenSub_union p U x y).1 (ht ▸ t.2)
    exact ⟨⟨x, hm.1⟩, ⟨y, hm.2⟩, h, rfl, rfl, Subtype.ext ht.symm⟩
  mul_injective _ _ h₁ h₂ _ := ⟨Subtype.ext h₁, Subtype.ext h₂⟩
  map_mul _ _ _ _ _ := Subtype.ext (Subtype.ext (Set.image_union _ _ _))
  mul_comm _ _ _ _ := Subtype.ext (Subtype.ext (Set.union_comm _ _))
  mul_assoc _ _ _ _ _ _ _ := Subtype.ext (Subtype.ext (Set.union_assoc _ _ _))

/-- The factorization space `Ran U → Ran X` of an open `U ⊆ X`. -/
def ranOpen : FactorizationSpace p :=
  ⟨(ranOpenSub p U).toFunctor, (ranOpenSub p U).ι, ranOpenStructure p U⟩

/-- The vacuum module of `Ran U` at `Z = Ran U`: the sub-prestack of `Z^⊆` of the pairs
`(z, y)` (`z ⊆ y`) with `y ∈ Ran U`. -/
def ranOpenVacuumSub : Subfunctor (ranSubsetPairOver p (ranOpen p U).toRan).toFunctor where
  obj S := {w | w.1.2 ∈ (ranOpenSub p U).obj S}
  map i _ hw := (ranOpenSub p U).map i hw

/-- The vacuum module of `Ran U` at `Ran U`, acting by `(x, (z, y)) ↦ (z, x ∪ y)`. -/
def ranOpenVacuum : FactorizationModule (ranOpen p U) (ranOpen p U).toRan where
  space := (ranOpenVacuumSub p U).toFunctor
  toBase := (ranOpenVacuumSub p U).ι
  act t m _ := ⟨⟨(m.1.1.1, (ranUnion p).app _ (t.1, m.1.1.2)),
      m.1.2.trans Set.subset_union_right⟩,
    (mem_ranOpenSub_union p U _ _).2 ⟨t.2, m.2⟩⟩
  toBase_act _ _ _ := rfl
  act_surjective m x w h hm := by
    have hy : (ranUnion p).app _ (x, w.1.2) ∈ (ranOpenSub p U).obj _ := by
      have h2 : m.1.1.2 = (ranUnion p).app _ (x, w.1.2) := congrArg Prod.snd hm
      rw [← h2]
      exact m.2
    have hm' := (mem_ranOpenSub_union p U x w.1.2).1 hy
    exact ⟨⟨x, hm'.1⟩, ⟨w, hm'.2⟩, h, rfl, rfl, Subtype.ext (Subtype.ext hm.symm)⟩
  act_injective _ _ ht hm _ := ⟨Subtype.ext ht, Subtype.ext hm⟩
  map_act _ _ _ _ _ :=
    Subtype.ext (Subtype.ext (Prod.ext rfl (Subtype.ext (Set.image_union _ _ _))))
  mul_act _ _ _ _ _ _ _ :=
    Subtype.ext (Subtype.ext (Prod.ext rfl (Subtype.ext (Set.union_assoc _ _ _))))

/-- The affine line `𝔸¹_ℚ = Spec ℚ[t] → Spec ℚ`. -/
abbrev lineOverQ : Spec (CommRingCat.of (Polynomial ℚ)) ⟶ Spec (CommRingCat.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ)))

/-- The open `𝔾_m = D(t) ⊆ 𝔸¹_ℚ`. -/
abbrev gmOpen : (Spec (CommRingCat.of (Polynomial ℚ))).Opens :=
  (Spec (CommRingCat.of (Polynomial ℚ))).basicOpen
    ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℚ))).inv Polynomial.X)

/-- The factorization structure of `Ran 𝔾_m → Ran 𝔸¹_ℚ` (union of disjoint points).
See more: GLC II (Kac–Moody localization and the FLE), B.1.6. -/
def gmFactorizationStructure :
    FactorizationStructure lineOverQ (ranOpenSub lineOverQ gmOpen).ι :=
  ranOpenStructure lineOverQ gmOpen

/-- The factorization space `Ran 𝔾_m → Ran 𝔸¹_ℚ` over the curve `𝔸¹_ℚ → Spec ℚ`.
See more: GLC II (Kac–Moody localization and the FLE), B.1.6. -/
def gmFactorizationSpace : FactorizationSpace lineOverQ :=
  ranOpen lineOverQ gmOpen

/-- The vacuum factorization module of `Ran 𝔾_m` at `Z = Ran 𝔾_m`.
See more: GLC II (Kac–Moody localization and the FLE), B.2.4. -/
def gmVacuumModule : FactorizationModule gmFactorizationSpace gmFactorizationSpace.toRan :=
  ranOpenVacuum lineOverQ gmOpen

/-- The test object `Spec ℚ` over `Spec ℚ`. -/
abbrev pointQ : AffineOver (Spec (CommRingCat.of ℚ)) :=
  CostructuredArrow.mk (Y := AffineScheme.Spec.obj (op (CommRingCat.of ℚ))) (𝟙 _)

/-- The origin `t = 0`, a section `Spec ℚ → 𝔸¹_ℚ`. -/
def originQ : forgetToScheme.obj pointQ.left ⟶ Spec (CommRingCat.of (Polynomial ℚ)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))

/-- The origin is a section of `𝔸¹_ℚ → Spec ℚ`. -/
theorem originQ_comp_lineOverQ : originQ ≫ lineOverQ = pointQ.hom := by
  change Spec.map _ ≫ Spec.map _ = 𝟙 _
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext q
  simp

/-- The origin does not lie in `𝔾_m = D(t)`. -/
theorem originQ_not_mem (y : forgetToScheme.obj pointQ.left) : originQ y ∉ (gmOpen : Set _) := by
  intro h
  have h' : originQ y ∈ gmOpen := h
  rw [gmOpen, basicOpen_eq_of_affine] at h'
  refine (PrimeSpectrum.mem_basicOpen _ _).1 h' ?_
  show Polynomial.X ∈ Ideal.comap (Polynomial.evalRingHom 0) (y : PrimeSpectrum ℚ).asIdeal
  simp

/-- The origin on `(Spec ℚ)_red`. -/
def originRed : (redPointsOver lineOverQ).obj (op pointQ) :=
  ⟨forgetToScheme.map (fromReduction.app pointQ.left) ≫ originQ, by
    rw [Category.assoc, originQ_comp_lineOverQ]⟩

/-- The point `{0}` of `Ran 𝔸¹_ℚ` over `Spec ℚ`. -/
def originRan : (ran lineOverQ).obj (op pointQ) :=
  ⟨{originRed}, Set.finite_singleton _, Set.singleton_nonempty _⟩

/-- `(Spec ℚ)_red` has a point. -/
theorem nonempty_reduction_pointQ :
    Nonempty (forgetToScheme.obj (reduction.obj pointQ.left)) := by
  show Nonempty (PrimeSpectrum _)
  refine PrimeSpectrum.nonempty_iff_nontrivial.2 (Ideal.Quotient.nontrivial_iff.2 ?_)
  have : Nonempty (⊤ : (Spec (CommRingCat.of ℚ)).Opens) :=
    ⟨⟨Classical.arbitrary (Spec (CommRingCat.of ℚ)), trivial⟩⟩
  have : Nontrivial ↑(unop (equivCommRingCat.functor.obj pointQ.left)) :=
    Scheme.component_nontrivial (Spec (CommRingCat.of ℚ)) ⊤
  rw [Ne, Ideal.eq_top_iff_one, mem_nilradical]
  exact not_isNilpotent_one

/-- `Ran 𝔾_m → Ran 𝔸¹_ℚ` is not surjective: over `Spec ℚ`, the origin `{0}` is a point of
`Ran 𝔸¹_ℚ` not in `Ran 𝔾_m`. (Non-triviality check of the model.) -/
theorem gmFactorizationSpace_not_surjective :
    ¬ Function.Surjective (gmFactorizationSpace.toRan.app (op pointQ)) := by
  rintro h
  obtain ⟨t, ht⟩ := h originRan
  obtain ⟨s⟩ := nonempty_reduction_pointQ
  have ht' : t.1 = originRan := ht
  have h1 : ∀ a ∈ originRan.1, Set.range a.1 ⊆ (gmOpen : Set _) := ht' ▸ t.2
  have h0 := h1 originRed (Set.mem_singleton _) ⟨s, rfl⟩
  exact originQ_not_mem _ (by rw [← Scheme.Hom.comp_apply]; exact h0)

end RT.Witnesses.AlgebraicGeometry.RanSpace.FactorizationSpace
