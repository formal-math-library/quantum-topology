import Canon.Topology.Knot.Khovanov.ArcAlgebra.Module
import Canon.Topology.Knot.Khovanov.Functor.Bimodule
import Canon.Topology.Knot.Khovanov.EulerTemperleyLieb

noncomputable section

open CategoryTheory Limits
open scoped TensorProduct Bicategory

namespace Khovanov

variable {k m n : ℕ}

namespace ArcBimodule

/-- `{s}` is additive.
See more: Khovanov, A functor-valued invariant of tangles, §2.8, p. 25, unnumbered.
Catalogue: qt-def-geometric-bimodule. -/
instance (s : ℤ) : (shift (m := m) (n := n) s).Additive where
  map_add := rfl

/-- `e` is a graded bimodule isomorphism `M ≅ ⊕ᵢ F(aᵢ){sᵢ}`.
See more: Khovanov, A functor-valued invariant of tangles, §2.8, p. 25, unnumbered.
Catalogue: qt-def-geometric-bimodule. -/
structure IsDiagramSum (M : ArcBimodule m n) {r : ℕ} (a : Fin r → FlatTangle m n)
    (s : Fin r → ℤ) (e : M.carrier ≃ₗ[ℤ] ∀ i, DiagramBimodule (a i)) : Prop where
  mem_grading_iff : ∀ j v, v ∈ M.grading j ↔ ∀ i, e v i ∈ DiagramBimodule.grading (a i) (j - s i)
  actLeft : ∀ x v i, e (M.actLeft x v) i = DiagramBimodule.actLeft (a i) x (e v i)
  actRight : ∀ v y i, e (M.actRight v y) i = DiagramBimodule.actRight (a i) (e v i) y

/-- `M` is geometric: `M ≅ ⊕ᵢ F(aᵢ){sᵢ}` for finitely many `aᵢ ∈ B̂ᵐₙ` (none: `M = 0`).
See more: Khovanov, A functor-valued invariant of tangles, §2.8, p. 25, unnumbered.
Catalogue: qt-def-geometric-bimodule. -/
def IsGeometric (M : ArcBimodule m n) : Prop :=
  ∃ (r : ℕ) (a : Fin r → FlatTangle m n) (s : Fin r → ℤ)
    (e : M.carrier ≃ₗ[ℤ] ∀ i, DiagramBimodule (a i)), M.IsDiagramSum a s e

/-- The biproduct `M × N` of `(m, n)`-bimodules: componentwise grading and actions.
See more: Khovanov, A functor-valued invariant of tangles, §2.8, p. 25, unnumbered.
Catalogue: qt-def-the-category-s-of-geometric-bimodules. -/
def prod (M N : ArcBimodule m n) : ArcBimodule m n where
  carrier := M.carrier × N.carrier
  grading j := (M.grading j).prod (N.grading j)
  isInternal := by
    have hA := M.isInternal
    have hB := N.isInternal
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hA hB ⊢
    refine ⟨iSupIndep_def.2 fun j => Submodule.disjoint_def.2 fun v hv hv' => ?_, ?_⟩
    · have hle : (⨆ k, ⨆ (_ : k ≠ j), (M.grading k).prod (N.grading k)) ≤
          (⨆ k, ⨆ (_ : k ≠ j), M.grading k).prod (⨆ k, ⨆ (_ : k ≠ j), N.grading k) :=
        iSup₂_le fun k hk => Submodule.prod_mono (le_iSup₂_of_le k hk le_rfl)
          (le_iSup₂_of_le k hk le_rfl)
      obtain ⟨h1, h2⟩ := Submodule.mem_prod.1 (hle hv')
      obtain ⟨h1', h2'⟩ := Submodule.mem_prod.1 hv
      exact Prod.ext (Submodule.disjoint_def.1 (iSupIndep_def.1 hA.1 j) _ h1' h1)
        (Submodule.disjoint_def.1 (iSupIndep_def.1 hB.1 j) _ h2' h2)
    · refine eq_top_iff.2 fun v _ => ?_
      have hl : (⨆ j, M.grading j).map (LinearMap.inl ℤ M.carrier N.carrier) ≤
          ⨆ j, (M.grading j).prod (N.grading j) := by
        rw [Submodule.map_iSup]
        exact iSup_mono fun j => Submodule.map_le_iff_le_comap.2 fun x hx =>
          Submodule.mem_comap.2 (Submodule.mem_prod.2 ⟨hx, zero_mem _⟩)
      have hr : (⨆ j, N.grading j).map (LinearMap.inr ℤ M.carrier N.carrier) ≤
          ⨆ j, (M.grading j).prod (N.grading j) := by
        rw [Submodule.map_iSup]
        exact iSup_mono fun j => Submodule.map_le_iff_le_comap.2 fun x hx =>
          Submodule.mem_comap.2 (Submodule.mem_prod.2 ⟨zero_mem _, hx⟩)
      have h1 := hl ⟨v.1, hA.2 ▸ Submodule.mem_top, rfl⟩
      have h2 := hr ⟨v.2, hB.2 ▸ Submodule.mem_top, rfl⟩
      have h3 := add_mem h1 h2
      rwa [LinearMap.inl_apply, LinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] at h3
  actLeft := LinearMap.mk₂ ℤ (fun x v => (M.actLeft x v.1, N.actLeft x v.2))
    (fun x x' v => by simp only [map_add, LinearMap.add_apply, Prod.mk_add_mk])
    (fun r x v => by simp only [map_zsmul, LinearMap.smul_apply, Prod.smul_mk])
    (fun x v v' => by simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk])
    (fun r x v => by simp only [Prod.smul_fst, Prod.smul_snd, map_zsmul, Prod.smul_mk])
  actRight := LinearMap.mk₂ ℤ (fun v y => (M.actRight v.1 y, N.actRight v.2 y))
    (fun v v' y => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, Prod.mk_add_mk])
    (fun r v y => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_zsmul, LinearMap.smul_apply, Prod.smul_mk])
    (fun v y y' => by simp only [map_add, Prod.mk_add_mk])
    (fun r v y => by simp only [map_zsmul, Prod.smul_mk])
  actLeft_mul x y v := Prod.ext (M.actLeft_mul x y v.1) (N.actLeft_mul x y v.2)
  actLeft_one v := Prod.ext (M.actLeft_one v.1) (N.actLeft_one v.2)
  actRight_mul v x y := Prod.ext (M.actRight_mul v.1 x y) (N.actRight_mul v.2 x y)
  actRight_one v := Prod.ext (M.actRight_one v.1) (N.actRight_one v.2)
  act_comm x v y := Prod.ext (M.act_comm x v.1 y) (N.act_comm x v.2 y)
  actLeft_mem i j x v hx hv := Submodule.mem_prod.2
    ⟨M.actLeft_mem i j x v.1 hx (Submodule.mem_prod.1 hv).1,
      N.actLeft_mem i j x v.2 hx (Submodule.mem_prod.1 hv).2⟩
  actRight_mem i j v y hv hy := Submodule.mem_prod.2
    ⟨M.actRight_mem i j v.1 y (Submodule.mem_prod.1 hv).1 hy,
      N.actRight_mem i j v.2 y (Submodule.mem_prod.1 hv).2 hy⟩

/-- The zero `(m, n)`-bimodule `0`.
See more: Khovanov, A functor-valued invariant of tangles, §2.8, p. 25, unnumbered.
Catalogue: qt-def-the-category-s-of-geometric-bimodules. -/
def zero (m n : ℕ) : ArcBimodule m n where
  carrier := PUnit
  grading _ := ⊥
  isInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (fun _ => disjoint_bot_left)
    (Submodule.eq_top_iff'.2 fun x => by rw [Subsingleton.elim x 0]; exact zero_mem _)
  actLeft := 0
  actRight := 0
  actLeft_mul _ _ _ := Subsingleton.elim _ _
  actLeft_one _ := Subsingleton.elim _ _
  actRight_mul _ _ _ := Subsingleton.elim _ _
  actRight_one _ := Subsingleton.elim _ _
  act_comm _ _ _ := Subsingleton.elim _ _
  actLeft_mem _ _ _ _ _ _ := (Submodule.mem_bot ℤ).2 (Subsingleton.elim _ _)
  actRight_mem _ _ _ _ _ _ := (Submodule.mem_bot ℤ).2 (Subsingleton.elim _ _)

/-- The carrier of `0` is a singleton.
See more: Khovanov, A functor-valued invariant of tangles, §2.8, p. 25, unnumbered.
Catalogue: qt-def-the-category-s-of-geometric-bimodules. -/
instance (m n : ℕ) : Subsingleton (zero m n).carrier := inferInstanceAs (Subsingleton PUnit)

/-- The biproduct bicone of `M × N`: projections and inclusions.
See more: Khovanov, A functor-valued invariant of tangles, §2.8, p. 25, unnumbered.
Catalogue: qt-def-the-category-s-of-geometric-bimodules. -/
def prodBicone (M N : ArcBimodule m n) : BinaryBicone M N where
  pt := M.prod N
  fst := ⟨LinearMap.fst ℤ _ _, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ hv => (Submodule.mem_prod.1 hv).1⟩
  snd := ⟨LinearMap.snd ℤ _ _, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ hv => (Submodule.mem_prod.1 hv).2⟩
  inl := ⟨LinearMap.inl ℤ _ _, fun x v => Prod.ext rfl (map_zero (N.actLeft x)).symm,
    fun v y => Prod.ext rfl (by
      change (0 : N.carrier) = N.actRight 0 y
      simp only [map_zero, LinearMap.zero_apply]),
    fun _ _ hv => Submodule.mem_prod.2 ⟨hv, zero_mem _⟩⟩
  inr := ⟨LinearMap.inr ℤ _ _, fun x v => Prod.ext (map_zero (M.actLeft x)).symm rfl,
    fun v y => Prod.ext (by
        change (0 : M.carrier) = M.actRight 0 y
        simp only [map_zero, LinearMap.zero_apply]) rfl,
    fun _ _ hv => Submodule.mem_prod.2 ⟨zero_mem _, hv⟩⟩
  inl_fst := Subtype.ext (LinearMap.ext fun _ => rfl)
  inl_snd := Subtype.ext (LinearMap.ext fun _ => rfl)
  inr_fst := Subtype.ext (LinearMap.ext fun _ => rfl)
  inr_snd := Subtype.ext (LinearMap.ext fun _ => rfl)

/-- `M × N` is a biproduct.
See more: Khovanov, A functor-valued invariant of tangles, §2.8, p. 25, unnumbered.
Catalogue: qt-def-the-category-s-of-geometric-bimodules. -/
def prodBiconeIsBilimit (M N : ArcBimodule m n) : (prodBicone M N).IsBilimit :=
  isBinaryBilimitOfTotal _ (Subtype.ext (LinearMap.ext fun v => Prod.ext (add_zero v.1)
    (zero_add v.2)))

/-- `(m, n)`-bimodules have finite biproducts.
See more: Khovanov, A functor-valued invariant of tangles, §2.8, p. 25, unnumbered.
Catalogue: qt-def-the-category-s-of-geometric-bimodules. -/
instance : HasBinaryBiproducts (ArcBimodule m n) :=
  ⟨fun M N => HasBinaryBiproduct.mk ⟨prodBicone M N, prodBiconeIsBilimit M N⟩⟩

/-- `0` is a zero object of `(m, n)`-bimodules.
See more: Khovanov, A functor-valued invariant of tangles, §2.8, p. 25, unnumbered.
Catalogue: qt-def-the-category-s-of-geometric-bimodules. -/
instance : HasZeroObject (ArcBimodule m n) :=
  IsZero.hasZeroObject (X := zero m n)
    ((IsZero.iff_id_eq_zero _).2 (Subtype.ext (LinearMap.ext fun _ => Subsingleton.elim _ _)))

/-- `(m, n)`-bimodules have finite biproducts (binary biproducts and a zero object).
See more: Khovanov, A functor-valued invariant of tangles, §2.8, p. 25, unnumbered.
Catalogue: qt-def-the-category-s-of-geometric-bimodules. -/
instance : HasFiniteBiproducts (ArcBimodule m n) :=
  have := hasFiniteProducts_of_has_binary_and_terminal (C := ArcBimodule m n)
  HasFiniteBiproducts.of_hasFiniteProducts

end ArcBimodule

/-- `Sᵐₙ`: geometric `(m, n)`-bimodules and grading-preserving bimodule homomorphisms.
See more: Khovanov, A functor-valued invariant of tangles, §2.8, p. 25, unnumbered.
Catalogue: qt-def-the-category-s-of-geometric-bimodules. -/
abbrev GeometricBimodule (m n : ℕ) : Type 1 :=
  ObjectProperty.FullSubcategory (ArcBimodule.IsGeometric (m := m) (n := n))

/-- `{s}` on `Sᵐₙ`: `F(aᵢ){sᵢ}` becomes `F(aᵢ){s + sᵢ}`.
See more: Khovanov, A functor-valued invariant of tangles, §2.8, p. 25, unnumbered.
Catalogue: qt-def-the-category-s-of-geometric-bimodules. -/
def GeometricBimodule.shift (s : ℤ) : GeometricBimodule m n ⥤ GeometricBimodule m n :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ ArcBimodule.shift s) fun M => by
    obtain ⟨r, a, t, e, h⟩ := M.property
    exact ⟨r, a, fun i => s + t i, e,
      ⟨fun j v => (h.1 (j - s) v).trans (by simp only [sub_sub]; exact Iff.rfl), h.2, h.3⟩⟩

/-- `{s}` on `Sᵐₙ` is additive.
See more: Khovanov, A functor-valued invariant of tangles, §2.8, p. 25, unnumbered.
Catalogue: qt-def-the-category-s-of-geometric-bimodules. -/
instance (s : ℤ) : (GeometricBimodule.shift (m := m) (n := n) s).Additive := by
  unfold GeometricBimodule.shift; infer_instance

namespace GeometricBimodule

/-- The biproduct bicone of `M × N` in `Sᵐₙ`.
See more: Khovanov, A functor-valued invariant of tangles, §2.8, p. 25, unnumbered.
Catalogue: qt-def-the-category-s-of-geometric-bimodules. -/
def prodBicone (M N : GeometricBimodule m n) : BinaryBicone M N where
  pt := ⟨M.obj.prod N.obj, by
    obtain ⟨r, a, s, e, h⟩ := M.property
    obtain ⟨r', a', s', e', h'⟩ := N.property
    let σ : Fin r ⊕ Fin r' ≃ Fin (r + r') := finSumFinEquiv
    let b : Fin r ⊕ Fin r' → FlatTangle m n := Sum.elim a a'
    let t : Fin r ⊕ Fin r' → ℤ := Sum.elim s s'
    let E : (M.obj.prod N.obj).carrier ≃ₗ[ℤ] ∀ i, DiagramBimodule (b i) :=
      (e.prodCongr e').trans
        (LinearEquiv.sumPiEquivProdPi ℤ _ _ fun i => DiagramBimodule (b i)).symm
    have key : ∀ (P : Fin r ⊕ Fin r' → Prop), (∀ i, P (σ.symm i)) ↔ ∀ k, P k :=
      fun P => ⟨fun H k => σ.symm_apply_apply k ▸ H (σ k), fun H i => H _⟩
    refine ⟨r + r', fun i => b (σ.symm i), fun i => t (σ.symm i),
      E.trans (LinearEquiv.piCongrLeft' ℤ _ σ), ⟨fun j v => ?_, fun x v i => ?_, fun v y i => ?_⟩⟩
    · refine (key fun k => E v k ∈ DiagramBimodule.grading (b k) (j - t k)).trans ?_ |>.symm
      rw [Sum.forall]
      exact ⟨fun H => Submodule.mem_prod.2 ⟨(h.1 j v.1).2 H.1, (h'.1 j v.2).2 H.2⟩,
        fun hv => ⟨(h.1 j v.1).1 (Submodule.mem_prod.1 hv).1,
          (h'.1 j v.2).1 (Submodule.mem_prod.1 hv).2⟩⟩
    · change E _ (σ.symm i) = DiagramBimodule.actLeft (b (σ.symm i)) x (E v (σ.symm i))
      generalize σ.symm i = k
      rcases k with k | k
      · exact h.2 x v.1 k
      · exact h'.2 x v.2 k
    · change E _ (σ.symm i) = DiagramBimodule.actRight (b (σ.symm i)) (E v (σ.symm i)) y
      generalize σ.symm i = k
      rcases k with k | k
      · exact h.3 v.1 y k
      · exact h'.3 v.2 y k⟩
  fst := ObjectProperty.homMk (ArcBimodule.prodBicone M.obj N.obj).fst
  snd := ObjectProperty.homMk (ArcBimodule.prodBicone M.obj N.obj).snd
  inl := ObjectProperty.homMk (ArcBimodule.prodBicone M.obj N.obj).inl
  inr := ObjectProperty.homMk (ArcBimodule.prodBicone M.obj N.obj).inr
  inl_fst := ObjectProperty.hom_ext _ (Subtype.ext (LinearMap.ext fun _ => rfl))
  inl_snd := ObjectProperty.hom_ext _ (Subtype.ext (LinearMap.ext fun _ => rfl))
  inr_fst := ObjectProperty.hom_ext _ (Subtype.ext (LinearMap.ext fun _ => rfl))
  inr_snd := ObjectProperty.hom_ext _ (Subtype.ext (LinearMap.ext fun _ => rfl))

/-- `M × N` is a biproduct in `Sᵐₙ`.
See more: Khovanov, A functor-valued invariant of tangles, §2.8, p. 25, unnumbered.
Catalogue: qt-def-the-category-s-of-geometric-bimodules. -/
def prodBiconeIsBilimit (M N : GeometricBimodule m n) : (prodBicone M N).IsBilimit :=
  isBinaryBilimitOfTotal _ (ObjectProperty.hom_ext _ (Subtype.ext (LinearMap.ext fun v =>
    Prod.ext (add_zero v.1) (zero_add v.2))))

/-- `Sᵐₙ` is additive: it has finite biproducts.
See more: Khovanov, A functor-valued invariant of tangles, §2.8, p. 25, unnumbered.
Catalogue: qt-def-the-category-s-of-geometric-bimodules. -/
instance : HasBinaryBiproducts (GeometricBimodule m n) :=
  ⟨fun M N => HasBinaryBiproduct.mk ⟨prodBicone M N, prodBiconeIsBilimit M N⟩⟩

/-- `0`, geometric as the empty sum, is a zero object of `Sᵐₙ`.
See more: Khovanov, A functor-valued invariant of tangles, §2.8, p. 25, unnumbered.
Catalogue: qt-def-the-category-s-of-geometric-bimodules. -/
instance : HasZeroObject (GeometricBimodule m n) :=
  IsZero.hasZeroObject (X := ⟨ArcBimodule.zero m n,
      ⟨0, Fin.elim0, Fin.elim0, LinearEquiv.ofSubsingleton _ _, ⟨fun j v => ⟨fun _ i => i.elim0,
        fun _ => by rw [Subsingleton.elim v 0]; exact zero_mem _⟩,
        fun _ _ i => i.elim0, fun _ _ i => i.elim0⟩⟩⟩)
    ((IsZero.iff_id_eq_zero _).2
      (ObjectProperty.hom_ext _ (Subtype.ext (LinearMap.ext fun _ => Subsingleton.elim _ _))))

/-- `Sᵐₙ` has finite biproducts (binary biproducts and a zero object).
See more: Khovanov, A functor-valued invariant of tangles, §2.8, p. 25, unnumbered.
Catalogue: qt-def-the-category-s-of-geometric-bimodules. -/
instance : HasFiniteBiproducts (GeometricBimodule m n) :=
  have := hasFiniteProducts_of_has_binary_and_terminal (C := GeometricBimodule m n)
  HasFiniteBiproducts.of_hasFiniteProducts

end GeometricBimodule

/-- The relations `(v x) ⊗ w - v ⊗ (x w)` of `M ⊗_{Hᵐ} N`, `ρ`, `l` the actions of `Hᵐ`.
See more: Khovanov, A functor-valued invariant of tangles, p. 26, prose, unnumbered.
Catalogue: qt-con-tensor-product-bifunctors-for-geometric-bimodules-and-module. -/
def balancedRel {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (ρ : M →ₗ[ℤ] ArcRing m →ₗ[ℤ] M) (l : ArcRing m →ₗ[ℤ] N →ₗ[ℤ] N) : Submodule ℤ (M ⊗[ℤ] N) :=
  Submodule.span ℤ {t | ∃ v x w, t = ρ v x ⊗ₜ w - v ⊗ₜ l x w}

/-- `M ⊗_{Hᵐ} N = (M ⊗_ℤ N) / balancedRel ρ l`.
See more: Khovanov, A functor-valued invariant of tangles, p. 26, prose, unnumbered.
Catalogue: qt-con-tensor-product-bifunctors-for-geometric-bimodules-and-module. -/
abbrev BalancedTensor {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (ρ : M →ₗ[ℤ] ArcRing m →ₗ[ℤ] M) (l : ArcRing m →ₗ[ℤ] N →ₗ[ℤ] N) : Type :=
  (M ⊗[ℤ] N) ⧸ (balancedRel ρ l : Submodule ℤ (M ⊗[ℤ] N))

/-- `M ⊗_{Hᵐ} N ≅ P` through `e`: degrees add and the outer actions are those of `M` and `N`.
See more: Khovanov, A functor-valued invariant of tangles, p. 26, prose, unnumbered.
Catalogue: qt-con-tensor-product-bifunctors-for-geometric-bimodules-and-module. -/
structure ArcBimodule.IsTensor (M : ArcBimodule k m) (N : ArcBimodule m n) (P : ArcBimodule k n)
    (e : BalancedTensor M.actRight N.actLeft ≃ₗ[ℤ] P.carrier) :
    Prop where
  mem_grading : ∀ i j v w, v ∈ M.grading i → w ∈ N.grading j →
    e (Submodule.Quotient.mk (v ⊗ₜ w)) ∈ P.grading (i + j)
  actLeft : ∀ x v w, e (Submodule.Quotient.mk (M.actLeft x v ⊗ₜ w)) =
    P.actLeft x (e (Submodule.Quotient.mk (v ⊗ₜ w)))
  actRight : ∀ v w y, e (Submodule.Quotient.mk (v ⊗ₜ N.actRight w y)) =
    P.actRight (e (Submodule.Quotient.mk (v ⊗ₜ w))) y

/-- `M ⊗_{Hⁿ} N ≅ P` through `e` for an `Hⁿ`-module `N`: degrees add, `Hᵐ` acts through `M`.
See more: Khovanov, A functor-valued invariant of tangles, p. 26, prose, unnumbered.
Catalogue: qt-con-tensor-product-bifunctors-for-geometric-bimodules-and-module. -/
structure ArcModule.IsTensor (M : ArcBimodule m n) (N : ArcModule n) (P : ArcModule m)
    (e : BalancedTensor M.actRight N.act ≃ₗ[ℤ] P.carrier) : Prop where
  mem_grading : ∀ i j v w, v ∈ M.grading i → w ∈ N.grading j →
    e (Submodule.Quotient.mk (v ⊗ₜ w)) ∈ P.grading (i + j)
  act : ∀ x v w, e (Submodule.Quotient.mk (M.actLeft x v ⊗ₜ w)) =
    P.act x (e (Submodule.Quotient.mk (v ⊗ₜ w)))

/-- The bifunctors `Sᵏₘ × Sᵐₙ → Sᵏₙ`, `Sᵐₙ × Hⁿ-mod → Hᵐ-mod`, `Sᵐₙ × HPⁿ-mod → HPᵐ-mod`:
on objects `⊗_H`, on morphisms `f ⊗ g`; the last is the second on projectives.
See more: Khovanov, A functor-valued invariant of tangles, p. 26, prose, unnumbered.
Catalogue: qt-con-tensor-product-bifunctors-for-geometric-bimodules-and-module. -/
structure GeometricBimodule.TensorBifunctors where
  /-- `(M, N) ↦ M ⊗_{Hᵐ} N`. -/
  bimodule : ∀ {k m n : ℕ}, GeometricBimodule k m ⥤ GeometricBimodule m n ⥤ GeometricBimodule k n
  bimoduleEquiv : ∀ {k m n : ℕ} (M : GeometricBimodule k m) (N : GeometricBimodule m n),
    BalancedTensor M.obj.actRight N.obj.actLeft ≃ₗ[ℤ]
      ((bimodule.obj M).obj N).obj.carrier
  isTensor : ∀ {k m n : ℕ} (M : GeometricBimodule k m) (N : GeometricBimodule m n),
    M.obj.IsTensor N.obj _ (bimoduleEquiv M N)
  map_tmul : ∀ {k m n : ℕ} {M M' : GeometricBimodule k m} {N N' : GeometricBimodule m n}
    (f : M ⟶ M') (g : N ⟶ N') v w, ((bimodule.map f).app N ≫ (bimodule.obj M').map g).hom.1
      (bimoduleEquiv M N (Submodule.Quotient.mk (v ⊗ₜ w))) =
        bimoduleEquiv M' N' (Submodule.Quotient.mk (f.hom.1 v ⊗ₜ g.hom.1 w))
  /-- `(M, N) ↦ M ⊗_{Hⁿ} N` on modules. -/
  module : ∀ {m n : ℕ}, GeometricBimodule m n ⥤ ArcModule n ⥤ ArcModule m
  moduleEquiv : ∀ {m n : ℕ} (M : GeometricBimodule m n) (N : ArcModule n),
    BalancedTensor M.obj.actRight N.act ≃ₗ[ℤ]
      ((module.obj M).obj N).carrier
  isTensorModule : ∀ {m n : ℕ} (M : GeometricBimodule m n) (N : ArcModule n),
    ArcModule.IsTensor M.obj N _ (moduleEquiv M N)
  map_tmul_module : ∀ {m n : ℕ} {M M' : GeometricBimodule m n} {N N' : ArcModule n}
    (f : M ⟶ M') (g : N ⟶ N') v w, ((module.map f).app N ≫ (module.obj M').map g).1
      (moduleEquiv M N (Submodule.Quotient.mk (v ⊗ₜ w))) =
        moduleEquiv M' N' (Submodule.Quotient.mk (f.hom.1 v ⊗ₜ g.1 w))
  /-- `(M, P) ↦ M ⊗_{Hⁿ} P` on projectives, the restriction of `module`. -/
  proj : ∀ {m n : ℕ}, GeometricBimodule m n ⥤ ProjArcModule n ⥤ ProjArcModule m
  projIso : ∀ {m n : ℕ}, proj (m := m) (n := n) ⋙ (Functor.whiskeringRight _ _ _).obj
    (ObjectProperty.ι _) ≅ module ⋙ (Functor.whiskeringLeft _ _ _).obj (ObjectProperty.ι _)

/-- `Kᵐₙ = K(Sᵐₙ)`: bounded complexes of geometric `(m, n)`-bimodules up to homotopy.
See more: Khovanov, A functor-valued invariant of tangles, §2.8, p. 26, unnumbered.
Catalogue: qt-def-the-category-k-of-complexes-of-geometric-bimodules. -/
abbrev GeometricHomotopyCategory (m n : ℕ) : Type 1 := ObjectProperty.FullSubcategory
  fun K : HomotopyCategory (GeometricBimodule m n) (.up ℤ) =>
    ∃ a b, CochainComplex.IsStrictlyGE K.as a ∧ CochainComplex.IsStrictlyLE K.as b

/-- `GB`: objects `n ≥ 0`, hom categories `Sᵐₙ` (an equivalence bijective on objects),
`f ≫ g = g ⊗_{Hᵐ} f`, whiskering the tensor product of maps with an identity; the identity
1-cell of `n` is `Hⁿ = F(Vert_{2n}){0}`. The 1-cells lie in `Type 1`, as the geometric bimodules
do: their underlying groups range over all of `Type`.
See more: Khovanov, A functor-valued invariant of tangles, §2.9, p. 26, unnumbered.
Catalogue: qt-def-the-2-category-gb-of-geometric-h-bimodules. -/
structure GeometricBimoduleBicategory where
  tensor : GeometricBimodule.TensorBifunctors
  bicategory : Bicategory.{0, 1} FlatTangle.TwoCategory.Obj
  homEquiv : letI := bicategory; ∀ n m : FlatTangle.TwoCategory.Obj,
    (n ⟶ m) ≌ GeometricBimodule m.as n.as
  obj_bijective : letI := bicategory; ∀ n m, Function.Bijective (homEquiv n m).functor.obj
  comp : letI := bicategory; ∀ {n m k : FlatTangle.TwoCategory.Obj} (f : n ⟶ m) (g : m ⟶ k),
    (homEquiv n k).functor.obj (f ≫ g) =
      (tensor.bimodule.obj ((homEquiv m k).functor.obj g)).obj ((homEquiv n m).functor.obj f)
  whiskerRight : letI := bicategory; ∀ {n m k : FlatTangle.TwoCategory.Obj} {f f' : n ⟶ m}
    (η : f ⟶ f') (g : m ⟶ k), (homEquiv n k).functor.map (η ▷ g) = eqToHom (comp f g) ≫
      (tensor.bimodule.obj _).map ((homEquiv n m).functor.map η) ≫ eqToHom (comp f' g).symm
  whiskerLeft : letI := bicategory; ∀ {n m k : FlatTangle.TwoCategory.Obj} (f : n ⟶ m)
    {g g' : m ⟶ k} (θ : g ⟶ g'), (homEquiv n k).functor.map (f ◁ θ) = eqToHom (comp f g) ≫
      (tensor.bimodule.map ((homEquiv m k).functor.map θ)).app _ ≫ eqToHom (comp f g').symm
  /-- The identity 1-cell of `n` is `F(t){0}`, `t` the identity diagram `Vert_{2n}`. -/
  id_isDiagramSum : letI := bicategory; ∀ n : FlatTangle.TwoCategory.Obj,
    ∃ (t : FlatTangle n.as n.as) (e : ((homEquiv n n).functor.obj (𝟙 n)).obj.carrier ≃ₗ[ℤ]
      (Fin 1 → DiagramBimodule t)), t.carrier = FlatTangle.vert n.as ∧
        ((homEquiv n n).functor.obj (𝟙 n)).obj.IsDiagramSum (fun _ => t) (fun _ => 0) e

/-- `K`: objects `n ≥ 0`, hom categories `Kᵐₙ`; `f ≫ g` is the total complex of `GB`'s tensor
product: its degree-`p` term is a biproduct of `gⁱ ⊗_{Hᵐ} fʲ`, `i + j = p`, its differential
`d_g ⊗ 1 + (-1)^i 1 ⊗ d_f`; the identity 1-cell of `n` is `GB`'s identity in degree `0`. The
1-cells lie in `Type 1`, as the complexes of geometric bimodules do.
See more: Khovanov, A functor-valued invariant of tangles, §5.4, unnumbered.
Catalogue: qt-def-the-2-category-k. -/
structure HomotopyBicategory where
  gb : GeometricBimoduleBicategory
  bicategory : Bicategory.{0, 1} FlatTangle.TwoCategory.Obj
  homEquiv : letI := bicategory; ∀ n m : FlatTangle.TwoCategory.Obj,
    (n ⟶ m) ≌ GeometricHomotopyCategory m.as n.as
  obj_bijective : letI := bicategory; ∀ n m, Function.Bijective (homEquiv n m).functor.obj
  /-- The bicone of `⊕_{i + j = p} gⁱ ⊗_{Hᵐ} fʲ`. -/
  compBicone : letI := bicategory; ∀ {n m k : FlatTangle.TwoCategory.Obj} (f : n ⟶ m)
    (g : m ⟶ k) (p : ℤ), Bicone fun i : {i : ℤ × ℤ // i.1 + i.2 = p} =>
      (gb.tensor.bimodule.obj (((homEquiv m k).functor.obj g).obj.as.X i.1.1)).obj
        (((homEquiv n m).functor.obj f).obj.as.X i.1.2)
  isBilimit : letI := bicategory; ∀ {n m k : FlatTangle.TwoCategory.Obj} (f : n ⟶ m)
    (g : m ⟶ k) (p : ℤ), (compBicone f g p).IsBilimit
  comp_X : letI := bicategory; ∀ {n m k : FlatTangle.TwoCategory.Obj} (f : n ⟶ m) (g : m ⟶ k)
    (p : ℤ), (compBicone f g p).pt = ((homEquiv n k).functor.obj (f ≫ g)).obj.as.X p
  /-- The `gⁱ ⊗ fʲ → gⁱ⁺¹ ⊗ fʲ` entry of the differential is `d_g ⊗ 1`. -/
  comp_d_left : letI := bicategory; ∀ {n m k : FlatTangle.TwoCategory.Obj} (f : n ⟶ m)
    (g : m ⟶ k) (i j : ℤ), (compBicone f g (i + j)).ι ⟨(i, j), rfl⟩ ≫
      eqToHom (comp_X f g (i + j)) ≫
        ((homEquiv n k).functor.obj (f ≫ g)).obj.as.d (i + j) (i + 1 + j) ≫
          eqToHom (comp_X f g (i + 1 + j)).symm ≫ (compBicone f g (i + 1 + j)).π ⟨(i + 1, j), rfl⟩ =
      (gb.tensor.bimodule.map (((homEquiv m k).functor.obj g).obj.as.d i (i + 1))).app
        (((homEquiv n m).functor.obj f).obj.as.X j)
  /-- The `gⁱ ⊗ fʲ → gⁱ ⊗ fʲ⁺¹` entry of the differential is `(-1)^i 1 ⊗ d_f`. -/
  comp_d_right : letI := bicategory; ∀ {n m k : FlatTangle.TwoCategory.Obj} (f : n ⟶ m)
    (g : m ⟶ k) (i j : ℤ), (compBicone f g (i + j)).ι ⟨(i, j), rfl⟩ ≫
      eqToHom (comp_X f g (i + j)) ≫
        ((homEquiv n k).functor.obj (f ≫ g)).obj.as.d (i + j) (i + (j + 1)) ≫
          eqToHom (comp_X f g (i + (j + 1))).symm ≫
            (compBicone f g (i + (j + 1))).π ⟨(i, j + 1), rfl⟩ =
      i.negOnePow • (gb.tensor.bimodule.obj (((homEquiv m k).functor.obj g).obj.as.X i)).map
        (((homEquiv n m).functor.obj f).obj.as.d j (j + 1))
  /-- Every other entry of the differential is `0`. -/
  comp_d_other : letI := bicategory; ∀ {n m k : FlatTangle.TwoCategory.Obj} (f : n ⟶ m)
    (g : m ⟶ k) (i j : ℤ) (l : {l : ℤ × ℤ // l.1 + l.2 = i + j + 1}), l.1 ≠ (i + 1, j) →
      l.1 ≠ (i, j + 1) → (compBicone f g (i + j)).ι ⟨(i, j), rfl⟩ ≫
        eqToHom (comp_X f g (i + j)) ≫
          ((homEquiv n k).functor.obj (f ≫ g)).obj.as.d (i + j) (i + j + 1) ≫
            eqToHom (comp_X f g (i + j + 1)).symm ≫ (compBicone f g (i + j + 1)).π l = 0
  /-- `η ▷ g` is the class of `1 ⊗ φ`, `φ` any representative of `η`: its `gⁱ ⊗ fʲ → gⁱ ⊗ f'ʲ`
  entry is `1 ⊗ φʲ`, every other entry `0`. -/
  whiskerRight : letI := bicategory; ∀ {n m k : FlatTangle.TwoCategory.Obj} {f f' : n ⟶ m}
    (η : f ⟶ f') (g : m ⟶ k)
    (φ : ((homEquiv n m).functor.obj f).obj.as ⟶ ((homEquiv n m).functor.obj f').obj.as),
    (HomotopyCategory.quotient _ _).map φ = ((homEquiv n m).functor.map η).hom →
    ∃ ψ : ((homEquiv n k).functor.obj (f ≫ g)).obj.as ⟶
        ((homEquiv n k).functor.obj (f' ≫ g)).obj.as,
      (HomotopyCategory.quotient _ _).map ψ = ((homEquiv n k).functor.map (η ▷ g)).hom ∧
      (∀ i j : ℤ, (compBicone f g (i + j)).ι ⟨(i, j), rfl⟩ ≫ eqToHom (comp_X f g (i + j)) ≫
        ψ.f (i + j) ≫ eqToHom (comp_X f' g (i + j)).symm ≫
          (compBicone f' g (i + j)).π ⟨(i, j), rfl⟩ =
        (gb.tensor.bimodule.obj (((homEquiv m k).functor.obj g).obj.as.X i)).map (φ.f j)) ∧
      ∀ (i j : ℤ) (l : {l : ℤ × ℤ // l.1 + l.2 = i + j}), l.1 ≠ (i, j) →
        (compBicone f g (i + j)).ι ⟨(i, j), rfl⟩ ≫ eqToHom (comp_X f g (i + j)) ≫
          ψ.f (i + j) ≫ eqToHom (comp_X f' g (i + j)).symm ≫ (compBicone f' g (i + j)).π l = 0
  /-- `f ◁ θ` is the class of `θ ⊗ 1`, `θ'` any representative of `θ`: its
  `gⁱ ⊗ fʲ → g'ⁱ ⊗ fʲ` entry is `θ'ⁱ ⊗ 1`, every other entry `0`. -/
  whiskerLeft : letI := bicategory; ∀ {n m k : FlatTangle.TwoCategory.Obj} (f : n ⟶ m)
    {g g' : m ⟶ k} (θ : g ⟶ g')
    (θ' : ((homEquiv m k).functor.obj g).obj.as ⟶ ((homEquiv m k).functor.obj g').obj.as),
    (HomotopyCategory.quotient _ _).map θ' = ((homEquiv m k).functor.map θ).hom →
    ∃ ψ : ((homEquiv n k).functor.obj (f ≫ g)).obj.as ⟶
        ((homEquiv n k).functor.obj (f ≫ g')).obj.as,
      (HomotopyCategory.quotient _ _).map ψ = ((homEquiv n k).functor.map (f ◁ θ)).hom ∧
      (∀ i j : ℤ, (compBicone f g (i + j)).ι ⟨(i, j), rfl⟩ ≫ eqToHom (comp_X f g (i + j)) ≫
        ψ.f (i + j) ≫ eqToHom (comp_X f g' (i + j)).symm ≫
          (compBicone f g' (i + j)).π ⟨(i, j), rfl⟩ =
        (gb.tensor.bimodule.map (θ'.f i)).app (((homEquiv n m).functor.obj f).obj.as.X j)) ∧
      ∀ (i j : ℤ) (l : {l : ℤ × ℤ // l.1 + l.2 = i + j}), l.1 ≠ (i, j) →
        (compBicone f g (i + j)).ι ⟨(i, j), rfl⟩ ≫ eqToHom (comp_X f g (i + j)) ≫
          ψ.f (i + j) ≫ eqToHom (comp_X f g' (i + j)).symm ≫ (compBicone f g' (i + j)).π l = 0
  /-- The identity 1-cell of `n` is `GB`'s identity `Hⁿ = F(Vert_{2n}){0}` in degree `0`. -/
  id_X : letI := bicategory; ∀ n : FlatTangle.TwoCategory.Obj,
    ∃ (M : GeometricBimodule n.as n.as) (t : FlatTangle n.as n.as)
      (e : M.obj.carrier ≃ₗ[ℤ] (Fin 1 → DiagramBimodule t)),
      Nonempty (((homEquiv n n).functor.obj (𝟙 n)).obj.as ≅
        (HomologicalComplex.single _ (.up ℤ) 0).obj M) ∧
      t.carrier = FlatTangle.vert n.as ∧ M.obj.IsDiagramSum (fun _ => t) (fun _ => 0) e

/-- `ψ₁ : KPⁿ → Kⁿ`, induced by the inclusion `HPⁿ-mod → Hⁿ-mod`.
See more: Khovanov, A functor-valued invariant of tangles, §5.3, unnumbered.
Catalogue: qt-con-inclusion-and-localization-functors-1-2. -/
def projInclusion (n : ℕ) : ProjArcHomotopyCategory n ⥤ ArcHomotopyCategory n :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (ObjectProperty.ι _).mapHomotopyCategory (.up ℤ))
    fun K => by
      obtain ⟨a, b, ha, hb⟩ := K.property
      have := ha; have := hb
      exact ⟨a, b, (inferInstance : CochainComplex.IsStrictlyGE
        (((ObjectProperty.ι _).mapHomologicalComplex (.up ℤ)).obj K.obj.as) a),
        (inferInstance : CochainComplex.IsStrictlyLE
        (((ObjectProperty.ι _).mapHomologicalComplex (.up ℤ)).obj K.obj.as) b)⟩

/-- `ψ₂ : Kⁿ → Dⁿ`, the localization `Qh` on bounded complexes (for `Hⁿ-mod` abelian: kernels,
cokernels, finite products and every coimage-image comparison an isomorphism).
See more: Khovanov, A functor-valued invariant of tangles, §5.3, unnumbered.
Catalogue: qt-con-inclusion-and-localization-functors-1-2. -/
def ArcHomotopyCategory.toDerived (n : ℕ) [HasKernels (ArcModule n)]
    [HasCokernels (ArcModule n)] [HasFiniteProducts (ArcModule n)]
    [∀ {X Y : ArcModule n} (f : X ⟶ Y), IsIso (Abelian.coimageImageComparison f)] :
    ArcHomotopyCategory n ⥤ ArcDerivedCategory n :=
  letI := Abelian.ofCoimageImageComparisonIsIso (C := ArcModule n)
  letI := HasDerivedCategory.standard (ArcModule n)
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ DerivedCategory.Qh) fun K => by
    obtain ⟨a, b, ha, hb⟩ := K.property
    have := ha; have := hb
    let e := ((DerivedCategory.quotientCompQhIso (ArcModule n)).app K.obj.as).symm
    exact ⟨⟨a, DerivedCategory.TStructure.t.isGE_of_iso e a⟩,
      ⟨b, DerivedCategory.TStructure.t.isLE_of_iso e b⟩⟩

/-- The bifunctors `Kᵐₙ × Kⁿ → Kᵐ` and `Kᵐₙ × KPⁿ → KPᵐ` of `GeometricBimodule.TensorBifunctors`
on bounded complexes: the degree-`p` term of `M ⊗ N` is the biproduct of `Mⁱ ⊗_{Hⁿ} Nʲ`,
`i + j = p`, its differential `d_M ⊗ 1 + (-1)^i 1 ⊗ d_N`; on morphisms `φ ⊗ 1` and `1 ⊗ ψ`; the
second is the first on projectives.
See more: Khovanov, A functor-valued invariant of tangles, §2.8, p. 26, unnumbered.
Catalogue: qt-def-the-category-k-of-complexes-of-geometric-bimodules. -/
structure GeometricHomotopyCategory.TensorBifunctors where
  tensor : GeometricBimodule.TensorBifunctors
  /-- `(M, N) ↦ M ⊗_{Hⁿ} N` on bounded complexes. -/
  module : ∀ {m n : ℕ},
    GeometricHomotopyCategory m n ⥤ ArcHomotopyCategory n ⥤ ArcHomotopyCategory m
  /-- The bicone of `⊕_{i + j = p} Mⁱ ⊗_{Hⁿ} Nʲ`. -/
  bicone : ∀ {m n : ℕ} (M : GeometricHomotopyCategory m n) (N : ArcHomotopyCategory n) (p : ℤ),
    Bicone fun i : {i : ℤ × ℤ // i.1 + i.2 = p} =>
      (tensor.module.obj (M.obj.as.X i.1.1)).obj (N.obj.as.X i.1.2)
  isBilimit : ∀ {m n : ℕ} (M : GeometricHomotopyCategory m n) (N : ArcHomotopyCategory n)
    (p : ℤ), (bicone M N p).IsBilimit
  module_X : ∀ {m n : ℕ} (M : GeometricHomotopyCategory m n) (N : ArcHomotopyCategory n)
    (p : ℤ), (bicone M N p).pt = ((module.obj M).obj N).obj.as.X p
  /-- The `Mⁱ ⊗ Nʲ → Mⁱ⁺¹ ⊗ Nʲ` entry of the differential is `d_M ⊗ 1`. -/
  d_left : ∀ {m n : ℕ} (M : GeometricHomotopyCategory m n) (N : ArcHomotopyCategory n)
    (i j : ℤ), (bicone M N (i + j)).ι ⟨(i, j), rfl⟩ ≫ eqToHom (module_X M N (i + j)) ≫
      ((module.obj M).obj N).obj.as.d (i + j) (i + 1 + j) ≫
        eqToHom (module_X M N (i + 1 + j)).symm ≫ (bicone M N (i + 1 + j)).π ⟨(i + 1, j), rfl⟩ =
      (tensor.module.map (M.obj.as.d i (i + 1))).app (N.obj.as.X j)
  /-- The `Mⁱ ⊗ Nʲ → Mⁱ ⊗ Nʲ⁺¹` entry of the differential is `(-1)^i 1 ⊗ d_N`. -/
  d_right : ∀ {m n : ℕ} (M : GeometricHomotopyCategory m n) (N : ArcHomotopyCategory n)
    (i j : ℤ), (bicone M N (i + j)).ι ⟨(i, j), rfl⟩ ≫ eqToHom (module_X M N (i + j)) ≫
      ((module.obj M).obj N).obj.as.d (i + j) (i + (j + 1)) ≫
        eqToHom (module_X M N (i + (j + 1))).symm ≫
          (bicone M N (i + (j + 1))).π ⟨(i, j + 1), rfl⟩ =
      i.negOnePow • (tensor.module.obj (M.obj.as.X i)).map (N.obj.as.d j (j + 1))
  /-- Every other entry of the differential is `0`. -/
  d_other : ∀ {m n : ℕ} (M : GeometricHomotopyCategory m n) (N : ArcHomotopyCategory n)
    (i j : ℤ) (l : {l : ℤ × ℤ // l.1 + l.2 = i + j + 1}), l.1 ≠ (i + 1, j) → l.1 ≠ (i, j + 1) →
      (bicone M N (i + j)).ι ⟨(i, j), rfl⟩ ≫ eqToHom (module_X M N (i + j)) ≫
        ((module.obj M).obj N).obj.as.d (i + j) (i + j + 1) ≫
          eqToHom (module_X M N (i + j + 1)).symm ≫ (bicone M N (i + j + 1)).π l = 0
  /-- `η ⊗ 1` is the class of `φ ⊗ 1`, `φ` any representative of `η`: its `Mⁱ ⊗ Nʲ → M'ⁱ ⊗ Nʲ`
  entry is `φⁱ ⊗ 1`, every other entry `0`. -/
  map_left : ∀ {m n : ℕ} {M M' : GeometricHomotopyCategory m n} (η : M ⟶ M')
    (N : ArcHomotopyCategory n) (φ : M.obj.as ⟶ M'.obj.as),
    (HomotopyCategory.quotient _ _).map φ = η.hom →
    ∃ ψ : ((module.obj M).obj N).obj.as ⟶ ((module.obj M').obj N).obj.as,
      (HomotopyCategory.quotient _ _).map ψ = ((module.map η).app N).hom ∧
      (∀ i j : ℤ, (bicone M N (i + j)).ι ⟨(i, j), rfl⟩ ≫ eqToHom (module_X M N (i + j)) ≫
        ψ.f (i + j) ≫ eqToHom (module_X M' N (i + j)).symm ≫
          (bicone M' N (i + j)).π ⟨(i, j), rfl⟩ =
        (tensor.module.map (φ.f i)).app (N.obj.as.X j)) ∧
      ∀ (i j : ℤ) (l : {l : ℤ × ℤ // l.1 + l.2 = i + j}), l.1 ≠ (i, j) →
        (bicone M N (i + j)).ι ⟨(i, j), rfl⟩ ≫ eqToHom (module_X M N (i + j)) ≫
          ψ.f (i + j) ≫ eqToHom (module_X M' N (i + j)).symm ≫ (bicone M' N (i + j)).π l = 0
  /-- `1 ⊗ θ` is the class of `1 ⊗ ψ'`, `ψ'` any representative of `θ`: its
  `Mⁱ ⊗ Nʲ → Mⁱ ⊗ N'ʲ` entry is `1 ⊗ ψ'ʲ`, every other entry `0`. -/
  map_right : ∀ {m n : ℕ} (M : GeometricHomotopyCategory m n) {N N' : ArcHomotopyCategory n}
    (θ : N ⟶ N') (ψ' : N.obj.as ⟶ N'.obj.as),
    (HomotopyCategory.quotient _ _).map ψ' = θ.hom →
    ∃ ψ : ((module.obj M).obj N).obj.as ⟶ ((module.obj M).obj N').obj.as,
      (HomotopyCategory.quotient _ _).map ψ = ((module.obj M).map θ).hom ∧
      (∀ i j : ℤ, (bicone M N (i + j)).ι ⟨(i, j), rfl⟩ ≫ eqToHom (module_X M N (i + j)) ≫
        ψ.f (i + j) ≫ eqToHom (module_X M N' (i + j)).symm ≫
          (bicone M N' (i + j)).π ⟨(i, j), rfl⟩ =
        (tensor.module.obj (M.obj.as.X i)).map (ψ'.f j)) ∧
      ∀ (i j : ℤ) (l : {l : ℤ × ℤ // l.1 + l.2 = i + j}), l.1 ≠ (i, j) →
        (bicone M N (i + j)).ι ⟨(i, j), rfl⟩ ≫ eqToHom (module_X M N (i + j)) ≫
          ψ.f (i + j) ≫ eqToHom (module_X M N' (i + j)).symm ≫ (bicone M N' (i + j)).π l = 0
  /-- `(M, P) ↦ M ⊗_{Hⁿ} P` on bounded complexes of projectives, the restriction of `module`
  along `ψ₁` (on objects and morphisms, through `projIso`). -/
  proj : ∀ {m n : ℕ},
    GeometricHomotopyCategory m n ⥤ ProjArcHomotopyCategory n ⥤ ProjArcHomotopyCategory m
  projIso : ∀ {m n : ℕ}, proj (m := m) (n := n) ⋙ (Functor.whiskeringRight _ _ _).obj
    (projInclusion m) ≅ module ⋙ (Functor.whiskeringLeft _ _ _).obj (projInclusion n)

end Khovanov
