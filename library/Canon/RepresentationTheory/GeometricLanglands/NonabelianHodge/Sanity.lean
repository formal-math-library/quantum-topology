import Canon.RepresentationTheory.GeometricLanglands.NonabelianHodge

open CategoryTheory Opposite Bundle TopPair Limits

local notation:max "ℂ^" n:max => EuclideanSpace ℂ (Fin n)

section DG

variable {k : Type*} [CommRing k] {C : Type*} [Category C] [Preadditive C] [Linear k C]
  [DGCategory k C]

/-- The identity of any object is an isomorphism of the d.g.c. (closed, of degree zero).
Catalogue: rt-def-isomorphism-differential-graded-category. -/
theorem CategoryTheory.DGCategory.nonempty_dgIso_refl (X : C) : Nonempty (DGCategory.DGIso X X) :=
  ⟨{ toIso := Iso.refl X, hom_mem := DGCategory.id_mem X, inv_mem := DGCategory.id_mem X,
     d_hom := DGCategory.d_id X, d_inv := DGCategory.d_id X }⟩

/-- An isomorphism of the d.g.c. makes its ends isomorphic in Simpson's sense
(`DGCategory.Isomorphic`: a closed degree-zero isomorphism exists).
Catalogue: rt-def-isomorphism-differential-graded-category. -/
theorem CategoryTheory.DGCategory.isomorphic_of_dgIso {X Y : C} (e : DGCategory.DGIso X Y) :
    DGCategory.Isomorphic X Y :=
  ⟨e.toIso, e.hom_mem, e.d_hom⟩

/-- Conversely, if `X` and `Y` are isomorphic in Simpson's sense, there is an isomorphism of the
d.g.c.: the inverse of a closed degree-zero isomorphism is automatically of degree zero (its
components of degree `i > 0` are killed by `e.hom ≫ -`) and closed (`d(e.hom ≫ e.inv) = d(𝟙)`).
Catalogue: rt-def-isomorphism-differential-graded-category. -/
theorem CategoryTheory.DGCategory.nonempty_dgIso_of_isomorphic {X Y : C}
    (h : DGCategory.Isomorphic X Y) : Nonempty (DGCategory.DGIso X Y) := by
  classical
  obtain ⟨e, he, hd⟩ := h
  have hinv : e.inv ∈ DGCategory.homDeg Y X 0 := by
    have hYX := DGCategory.isInternal (k := k) Y X
    have hXX := DGCategory.isInternal (k := k) X X
    let f : ∀ i, DGCategory.homDeg (k := k) Y X i →ₗ[k] DGCategory.homDeg (k := k) X X i :=
      fun i => (Linear.leftComp k X e.hom).restrict (fun x hx => by
        simpa using DGCategory.comp_mem he hx)
    let c := (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hYX).symm e.inv
    have hc : DirectSum.coeLinearMap (DGCategory.homDeg Y X) c = e.inv :=
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hYX).apply_symm_apply e.inv
    have hXXinj : Function.Injective (DirectSum.coeLinearMap (DGCategory.homDeg (k := k) X X)) :=
      hXX.injective
    have hcomm : ∀ x, DirectSum.coeLinearMap (DGCategory.homDeg X X) (DirectSum.lmap f x) =
        e.hom ≫ DirectSum.coeLinearMap (DGCategory.homDeg Y X) x := by
      intro x
      induction x using DirectSum.induction_on with
      | zero => simp
      | of i y => simp [f, Linear.leftComp]
      | add x y hx hy => simp only [map_add, hx, hy, Preadditive.comp_add]
    have key : DirectSum.lmap f c = DirectSum.of _ 0 ⟨𝟙 X, DGCategory.id_mem X⟩ := by
      apply hXXinj
      rw [hcomm, hc, e.hom_inv_id, DirectSum.coeLinearMap_of]
    have hzero : ∀ i, i ≠ 0 → c i = 0 := by
      intro i hi
      have h1 := congrArg (fun x => (x i : X ⟶ X)) key
      rw [DirectSum.lmap_apply, DirectSum.of_eq_of_ne _ _ _ hi] at h1
      have h2 : e.hom ≫ (c i : Y ⟶ X) = 0 := by simpa [f] using h1
      ext1
      simpa using h2
    have hc0 : c = DirectSum.of _ 0 (c 0) := by
      ext i : 1
      by_cases hi : i = 0
      · subst hi; simp
      · rw [hzero i hi, DirectSum.of_eq_of_ne _ _ _ hi]
    rw [← hc, hc0, DirectSum.coeLinearMap_of]
    exact (c 0).2
  have hdinv : DGCategory.d Y X e.inv = 0 := by
    have h := DGCategory.d_comp (k := k) e.hom hinv
    rw [e.hom_inv_id, DGCategory.d_id, hd] at h
    simpa using h.symm
  exact ⟨⟨e, he, hinv, hd, hdinv⟩⟩

/-- A functor of d.g.c.'s carries isomorphisms of the d.g.c. to isomorphisms of the d.g.c.
Catalogue: rt-def-isomorphism-differential-graded-category. -/
theorem CategoryTheory.DGCategory.nonempty_dgIso_map {D : Type*} [Category D] [Preadditive D]
    [Linear k D] [DGCategory k D] (F : DGFunctor k C D) {X Y : C} (e : DGCategory.DGIso X Y) :
    Nonempty (DGCategory.DGIso (F.obj X) (F.obj Y)) := by
  have h0 : ∀ {U V : C}, F.map (0 : U ⟶ V) = 0 := fun {U V} => by
    simpa using F.map_smul (0 : k) (0 : U ⟶ V)
  have hd : DGCategory.d _ _ (F.map e.hom) = 0 := by rw [← F.map_d, e.d_hom, h0]
  have hd' : DGCategory.d _ _ (F.map e.inv) = 0 := by rw [← F.map_d, e.d_inv, h0]
  exact ⟨⟨F.mapIso e.toIso, F.map_mem e.hom_mem, F.map_mem e.inv_mem, hd, hd'⟩⟩

end DG

section Groupoid

variable {G : Type*} [Group G]

/-- `c` is a morphism from the identity representation of `G` to its conjugate `γ ↦ cγc⁻¹`
(`g : ρ ⟶ ρ'` when `gρ = ρ'g`, not `ρg = gρ'`).
Catalogue: rt-def-groupoid-representations-algebraic-group-g. -/
theorem RepresentationGroupoid.exists_hom_id_conj (c : G) :
    ∃ f : (⟨MonoidHom.id G⟩ : RepresentationGroupoid G G) ⟶
      ⟨(MulAut.conj c).toMonoidHom⟩, f.1 = c := by
  show ∃ f : {g : G // ∀ γ, g * γ = (MulAut.conj c) γ * g}, f.1 = c
  exact ⟨⟨c, fun γ => by simp [mul_assoc]⟩, rfl⟩

/-- An automorphism of the identity representation of `G` is central: morphisms must intertwine.
Catalogue: rt-def-groupoid-representations-algebraic-group-g. -/
theorem RepresentationGroupoid.mem_center_of_endo
    (f : (⟨MonoidHom.id G⟩ : RepresentationGroupoid G G) ⟶ ⟨MonoidHom.id G⟩) :
    f.1 ∈ Subgroup.center G :=
  Subgroup.mem_center_iff.2 fun γ => (f.2 γ).symm

/-- The trivial group `Γ = 1` has a single representation, and every `g ∈ G` is an endomorphism
of it: its automorphism group is all of `G`.
Catalogue: rt-def-groupoid-representations-algebraic-group-g. -/
theorem RepresentationGroupoid.exists_endo_punit (ρ : RepresentationGroupoid PUnit G) (g : G) :
    ∃ f : ρ ⟶ ρ, f.1 = g :=
  ⟨⟨g, fun γ => by rw [Subsingleton.elim γ 1, map_one, one_mul, mul_one]⟩, rfl⟩

/-- `Aut(ρ)` is the centraliser of `ρ(Γ)` in `G`.
Catalogue: rt-def-groupoid-representations-algebraic-group-g. -/
theorem RepresentationGroupoid.exists_endo_iff_mem_centralizer {Γ : Type*} [Group Γ]
    (ρ : RepresentationGroupoid Γ G) (g : G) :
    (∃ f : ρ ⟶ ρ, f.1 = g) ↔ g ∈ Subgroup.centralizer (Set.range ρ.rep) := by
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · rintro ⟨f, rfl⟩ _ ⟨γ, rfl⟩
    exact (f.2 γ).symm
  · intro h
    exact ⟨⟨g, fun γ => (h _ ⟨γ, rfl⟩).symm⟩, rfl⟩

/-- `Hom(ρ, ρ')` is nonempty iff `ρ'` is conjugate to `ρ`: `ρ' = g ρ g⁻¹` for some `g ∈ G`.
Catalogue: rt-def-groupoid-representations-algebraic-group-g. -/
theorem RepresentationGroupoid.nonempty_hom_iff {Γ : Type*} [Group Γ]
    (ρ ρ' : RepresentationGroupoid Γ G) :
    Nonempty (ρ ⟶ ρ') ↔ ∃ g : G, ∀ γ, ρ'.rep γ = g * ρ.rep γ * g⁻¹ := by
  constructor
  · rintro ⟨f⟩
    exact ⟨f.1, fun γ => by rw [f.2 γ, mul_inv_cancel_right]⟩
  · rintro ⟨g, hg⟩
    exact ⟨⟨g, fun γ => by rw [hg γ, inv_mul_cancel_right]⟩⟩

end Groupoid

section Chern

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {V : Type}
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] {ρ : Representation ℂ H V}
  {P : UniversalPrincipalBundle H} {n : ℕ}

/-- The identification of the induced bundle with `EH ×_H V` lies over `BH`: `[x, v] ↦ [x]`.
Catalogue: rt-def-chern-class. -/
theorem Representation.BorelVectorBundle.proj_toBorel (β : ρ.BorelVectorBundle P n)
    (z : TotalSpace ℂ^n β.fibre) :
    Quot.lift (fun a : P.E × V => (Quotient.mk _ a.1 : Quotient (MulAction.orbitRel H P.E)))
      (by
        rintro a b ⟨h, rfl⟩
        exact Quotient.sound (MulAction.orbitRel_apply.2
          (MulAction.mem_orbit_iff.2 ⟨h⁻¹, inv_smul_smul h a.1⟩)))
      (β.toBorel z) = z.proj := by
  obtain ⟨b, e⟩ := z
  obtain ⟨x, rfl⟩ := Quotient.exists_rep b
  obtain ⟨L, hL⟩ := β.toBorel_mk x
  rw [hL]

/-- Every fibre of the induced bundle is `ℂ`-linearly isomorphic to `V`.
Catalogue: rt-def-chern-class. -/
theorem Representation.BorelVectorBundle.nonempty_fibre_equiv (β : ρ.BorelVectorBundle P n)
    (b : Quotient (MulAction.orbitRel H P.E)) : Nonempty (β.fibre b ≃ₗ[ℂ] V) := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep b
  obtain ⟨L, -⟩ := β.toBorel_mk x
  exact ⟨L⟩

/-- The rank `n` of the induced bundle is `dim V`.
Catalogue: rt-def-chern-class. -/
theorem Representation.BorelVectorBundle.finrank_eq (β : ρ.BorelVectorBundle P n) :
    Module.finrank ℂ V = n := by
  let e₀ : P.E := (ContractibleSpace.hequiv_unit P.E).some.invFun ()
  obtain ⟨L, -⟩ := β.toBorel_mk e₀
  let b := Quotient.mk (MulAction.orbitRel H P.E) e₀
  let e := (trivializationAt ℂ^n β.fibre b).continuousLinearEquivAt ℂ b
    (FiberBundle.mem_baseSet_trivializationAt' b)
  rw [← L.finrank_eq, e.toLinearEquiv.finrank_eq, finrank_euclideanSpace, Fintype.card_fin]

variable {T : OrdinaryCohomologyWithCup.{0} ℤ} (c : Bundle.ChernClasses T)

/-- `cᵢ(V) = 0` above the rank `n` of the induced bundle.
Catalogue: rt-def-chern-class. -/
theorem Representation.BorelVectorBundle.chernClass_of_lt (β : ρ.BorelVectorBundle P n) {i : ℕ}
    (h : n < i) : β.chernClass c i = 0 :=
  c.chernClass_of_lt i n h β.fibre

/-- The top Chern class `cₙ(V)` is the Euler class of the underlying real bundle of `EH ×_H V`.
Catalogue: rt-def-chern-class. -/
theorem Representation.BorelVectorBundle.chernClass_self (β : ρ.BorelVectorBundle P n) :
    β.chernClass c n =
      ((T.A _).map (TopPair.incl.map (TopCat.ofHom
        ⟨zeroSection ℂ^n β.fibre,
          Trivialization.continuous_zeroSection ℂ⟩)).op).hom
        (((T.A _).map (TopPair.j (thomPair ℂ^n β.fibre)).op).hom (c.thomClass n β.fibre)) :=
  c.chernClass_self n β.fibre

/-- The zero representation `V = 0` has `cᵢ(V) = 0` for every `i > 0`.
Catalogue: rt-def-chern-class. -/
theorem Representation.BorelVectorBundle.chernClass_eq_zero_of_subsingleton [Subsingleton V]
    (β : ρ.BorelVectorBundle P n) {i : ℕ} (hi : 0 < i) : β.chernClass c i = 0 := by
  have hn : n = 0 := by rw [← β.finrank_eq, Module.finrank_zero_of_subsingleton]
  subst hn
  exact β.chernClass_of_lt c hi

end Chern

section Quantization

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k g K : Type*} [Field k] [LieRing g] [LieAlgebra k g] [Group K]

/-- For the trivial action of `K`, every `p ∈ Symⁿ(𝔤/𝔨)` is the symbol of the class of a tensor
lifting it, so the local quantization condition holds (no PBW needed for surjectivity).
Catalogue: rt-def-local-quantization-condition. -/
theorem LieAlgebra.localQuantizationCondition_one (𝔨 : LieSubalgebra k g) :
    LieAlgebra.LocalQuantizationCondition (K := K) 𝔨 1 (fun _ _ _ => rfl) (fun _ _ hx => hx) := by
  have key : ∀ F : g →ₗ⁅k⁆ g, (∀ x, F x = x) → ∀ u,
      UniversalEnvelopingAlgebra.lift k ((UniversalEnvelopingAlgebra.ι k (L := g)).comp F) u =
        u := by
    intro F hF u
    have : UniversalEnvelopingAlgebra.lift k ((UniversalEnvelopingAlgebra.ι k (L := g)).comp F) =
        AlgHom.id k _ := by
      ext x
      simp [hF]
    rw [this]
    rfl
  dsimp only [LieAlgebra.LocalQuantizationCondition]
  intro n t _ _
  refine ⟨(UniversalEnvelopingAlgebra.mkAlgHom k g).toLinearMap t, fun κ => ?_, ?_⟩
  · rw [key, sub_self]
    · exact zero_mem _
    · intro x
      rfl
  · rw [sub_self]
    exact zero_mem _

/-- The condition depends on `K` only through its image: it is unchanged along a surjection
`K' ↠ K`.
Catalogue: rt-def-local-quantization-condition. -/
theorem LieAlgebra.localQuantizationCondition_comp_iff {K' : Type*} [Group K']
    (𝔨 : LieSubalgebra k g) (Ad : K →* Module.End k g)
    (hAd : ∀ κ x y, Ad κ ⁅x, y⁆ = ⁅Ad κ x, Ad κ y⁆) (h𝔨 : ∀ κ, ∀ x ∈ 𝔨, Ad κ x ∈ 𝔨)
    (φ : K' →* K) (hφ : Function.Surjective φ) :
    LieAlgebra.LocalQuantizationCondition 𝔨 (Ad.comp φ) (fun κ => hAd (φ κ))
        (fun κ => h𝔨 (φ κ)) ↔
      LieAlgebra.LocalQuantizationCondition 𝔨 Ad hAd h𝔨 := by
  dsimp only [LieAlgebra.LocalQuantizationCondition]
  constructor
  · intro h n t ht hp
    obtain ⟨u, hu, hu'⟩ := h n t ht fun κ' => hp (φ κ')
    refine ⟨u, fun κ => ?_, hu'⟩
    obtain ⟨κ', rfl⟩ := hφ κ
    exact hu κ'
  · intro h n t ht hp
    obtain ⟨u, hu, hu'⟩ := h n t ht fun κ => by
      obtain ⟨κ', rfl⟩ := hφ κ
      exact hp κ'
    exact ⟨u, fun κ' => hu (φ κ'), hu'⟩

/-- For `𝔨 = 𝔤` (so `𝔤/𝔨 = 0`) the condition holds for every action of `K`: in degree `0` a
scalar is its own invariant lift, and in degree `n > 0` every tensor lies in `(U𝔤)𝔤`.
Catalogue: rt-def-local-quantization-condition. -/
theorem LieAlgebra.localQuantizationCondition_top (Ad : K →* Module.End k g)
    (hAd : ∀ κ x y, Ad κ ⁅x, y⁆ = ⁅Ad κ x, Ad κ y⁆) :
    LieAlgebra.LocalQuantizationCondition (⊤ : LieSubalgebra k g) Ad hAd
      (fun _ _ _ => LieSubalgebra.mem_top _) := by
  unfold LieAlgebra.LocalQuantizationCondition
  dsimp only
  intro n t ht _
  cases n with
  | zero =>
    refine ⟨UniversalEnvelopingAlgebra.mkAlgHom k g t, fun κ => ?_, by simp⟩
    rw [pow_zero, Submodule.mem_one] at ht
    obtain ⟨c, rfl⟩ := ht
    simp
  | succ m =>
    refine ⟨0, fun κ => by simp, ?_⟩
    rw [zero_sub]
    refine Submodule.neg_mem _ (Submodule.mem_sup_right ?_)
    rw [pow_succ] at ht
    refine Submodule.mul_induction_on ht (fun a _ b hb => ?_) (fun x y hx hy => ?_)
    · obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hb
      simp only [AlgHom.toLinearMap_apply, map_mul]
      rw [Submodule.restrictScalars_mem]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, by simp, rfl⟩)
    · rw [map_add]
      exact add_mem hx hy

end Quantization

