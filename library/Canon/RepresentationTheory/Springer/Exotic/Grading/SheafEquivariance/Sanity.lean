import Canon.AlgebraicGeometry.DModule.Twisted.Gerbe
import Canon.AlgebraicGeometry.GIT.Stability.Sanity
import Canon.Lemmas.ComplementaryLemmas.GmWeights.Blocks
import Canon.Lemmas.ComplementaryLemmas.GmWeights.Coordinate
import Canon.Lemmas.ClassicalLanglands.Picard.UnitAutomorphisms
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

namespace ComplementaryLemmas.SheafEquivariance

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry Scheme.Modules
open AlgebraicGeometry.GITStability
  (unitTwist pullbackIsoComp_unitTwist pullbackCongr_unit unitTwist_inj unitTwist_trans pullUnit)
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped TensorProduct

section Line

variable {S : Scheme.{u}} (G Z : Over S) [GrpObj G] [ModObj G Z]

theorem pullUnit_over {X Y W : Over S} {f : X ⟶ Y} {g : Y ⟶ W} {h : X ⟶ W} (w : f ≫ g = h)
    (u : Γ(W.left, ⊤)ˣ) : pullUnit f.left (pullUnit g.left u) = pullUnit h.left u := by
  rw [GITStability.pullUnit_pullUnit, ← Over.comp_left, w]

theorem pullUnit_one {X Y : Scheme.{u}} (f : X ⟶ Y) : pullUnit f 1 = 1 := map_one _

theorem pullUnit_mul {X Y : Scheme.{u}} (f : X ⟶ Y) (u v : Γ(Y, ⊤)ˣ) :
    pullUnit f (u * v) = pullUnit f u * pullUnit f v := map_mul _ _ _

/-- The structure sheaf of `Z` with the equivariant structure in which `G` acts through a character
`χ⁻¹` on the fibres: multiplication by the invertible function `χ` on `G`, which is one at the unit
and multiplicative. -/
noncomputable def ofCharacter (χ : Γ(G.left, ⊤)ˣ) (h1 : pullUnit η[G].left χ = 1)
    (hm : pullUnit μ[G].left χ = pullUnit (fst G G).left χ * pullUnit (snd G G).left χ) :
    SheafEquivariance G Z (SheafOfModules.unit Z.left.ringCatSheaf) where
  iso := unitTwist (γ[G, Z] : G ⊗ Z ⟶ Z).left (snd G Z).left (pullUnit (fst G Z).left χ)
  iso_unit := by
    rw [pullbackIsoComp_unitTwist, pullbackCongr_unit]
    refine (unitTwist_inj _ _).2 ?_
    rw [pullUnit_over (h := toUnit Z ≫ η[G]) (by simp), Over.comp_left,
      ← GITStability.pullUnit_pullUnit, h1, pullUnit_one]
  iso_cocycle := by
    rw [pullbackIsoComp_unitTwist, pullbackIsoComp_unitTwist, pullbackIsoComp_unitTwist,
      pullbackCongr_unit, pullbackCongr_unit, pullbackCongr_unit, unitTwist_trans,
      unitTwist_trans, unitTwist_trans, unitTwist_trans, _root_.one_mul, _root_.one_mul,
      _root_.mul_one]
    refine (unitTwist_inj _ _).2 ?_
    have ha : (α_ G G Z).inv ≫ fst (G ⊗ G) Z = G ◁ fst G Z := by ext <;> simp
    rw [pullUnit_over (h := G ◁ fst G Z ≫ μ[G]) (by simp [reassoc_of% ha]), Over.comp_left,
      ← GITStability.pullUnit_pullUnit, hm, pullUnit_mul, pullUnit_over (h := fst G (G ⊗ Z)) (by simp),
      pullUnit_over (h := snd G (G ⊗ Z) ≫ fst G Z) (by simp),
      pullUnit_over (h := fst G (G ⊗ Z)) (by simp)]
    rfl

/-- The equivariant structures on an invertible sheaf are its linearizations. -/
noncomputable def linearizationEquiv (L : Z.left.Modules) (hL : ∀ x : Z.left, ∃ U : Z.left.Opens, x ∈ U ∧
      Nonempty (L.restrict U.ι ≅ SheafOfModules.unit (U : Scheme).ringCatSheaf)) :
    SheafEquivariance G Z L ≃ {P : LinearizedInvertibleSheaf G Z // P.L = L} where
  toFun e := ⟨⟨L, hL, e.iso, e.iso_unit, e.iso_cocycle⟩, rfl⟩
  invFun P := P.2 ▸ ⟨P.1.iso, P.1.iso_unit, P.1.iso_cocycle⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨P, rfl⟩
    rfl

end Line

section Scalars

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}}

theorem mulSection_eq_globalSMul (r : Γ(X, ⊤)) :
    GITStability.mulSection r = globalSMul (SheafOfModules.unit X.ringCatSheaf) r :=
  GITStability.unit_hom_ext fun U x => _root_.mul_comm (G := Γ(X, U.unop)) x _

theorem eq_globalSMul (f : SheafOfModules.unit X.ringCatSheaf ⟶ SheafOfModules.unit X.ringCatSheaf) :
    ∃ r : Γ(X, ⊤), f = globalSMul (SheafOfModules.unit X.ringCatSheaf) r := by
  refine ⟨unitEndEval f, unitEndEval_injective ?_⟩
  refine Eq.trans ?_ (mul_one (X.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op
    (unitEndEval f))).symm
  exact (ConcreteCategory.congr_hom (X.presheaf.map_id (Opposite.op ⊤)) (unitEndEval f)).symm

theorem globalSMul_unit_injective {r s : Γ(X, ⊤)}
    (h : globalSMul (SheafOfModules.unit X.ringCatSheaf) r = globalSMul _ s) : r = s :=
  GITStability.mulSection_injective (by
    rw [mulSection_eq_globalSMul, mulSection_eq_globalSMul, h])

theorem globalSMul_pullback_unit_injective (f : X ⟶ Y) {r s : Γ(X, ⊤)}
    (h : globalSMul ((Scheme.Modules.pullback f).obj (SheafOfModules.unit Y.ringCatSheaf)) r =
      globalSMul _ s) : r = s := by
  refine globalSMul_unit_injective ?_
  have hr := globalSMul_naturality (GITStability.pullbackUnit f) r
  have hs := globalSMul_naturality (GITStability.pullbackUnit f) s
  rw [h] at hr
  exact (cancel_epi (GITStability.pullbackUnit f)).1 (hr.symm.trans hs)

theorem unitTwist_hom_mul (f g : X ⟶ Y) (u v : Γ(X, ⊤)ˣ) :
    (unitTwist f g (u * v)).hom = (unitTwist f g u).hom ≫ globalSMul _ (v : Γ(X, ⊤)) := by
  rw [← unitTwist_trans f g g, Iso.trans_hom]
  refine congrArg ((unitTwist f g u).hom ≫ ·) ?_
  refine (cancel_mono (GITStability.pullbackUnit g)).1 ?_
  refine (GITStability.unitTwist_hom_comp_pullbackUnit g g v).trans ?_
  rw [mulSection_eq_globalSMul]
  exact (globalSMul_naturality (GITStability.pullbackUnit g) _).symm

end Scalars

section Weights

set_option backward.isDefEq.respectTransparency.types false

variable (k : Type u) [CommRing k]

theorem gmCoordinate_add (m n : ℤ) :
    gmCoordinate k (m + n) = gmCoordinate k m * gmCoordinate k n := by
  rw [gmCoordinate, LaurentPolynomial.T_add]
  exact map_mul _ _ _

theorem gmCoordinate_zero : gmCoordinate k 0 = 1 := by
  rw [gmCoordinate, LaurentPolynomial.T_zero]
  exact map_one _

/-- The invertible function `T ^ n` on the multiplicative group. -/
noncomputable def gmUnit (n : ℤ) : Γ((multiplicativeGroup k).left, ⊤)ˣ where
  val := gmCoordinate k n
  inv := gmCoordinate k (-n)
  val_inv := by rw [← gmCoordinate_add, add_neg_cancel, gmCoordinate_zero]
  inv_val := by rw [← gmCoordinate_add, neg_add_cancel, gmCoordinate_zero]

variable {k} (X : Over (Spec (CommRingCat.of k))) [ModObj (multiplicativeGroup k) X]

/-- The structure sheaf with the equivariant structure in which `t` in `𝔾ₘ` acts on the fibres
through `t ^ w`. -/
noncomputable def line (w : ℤ) : SheafEquivariance (multiplicativeGroup k) X
    (SheafOfModules.unit X.left.ringCatSheaf) :=
  ofCharacter (multiplicativeGroup k) X (gmUnit k (-w)) (Units.ext (appTop_one_gmCoordinate k _))
    (Units.ext (appTop_mul_gmCoordinate k _))

theorem line_iso_hom (w : ℤ) : (line X w).iso.hom =
    (unitTwist (γ[multiplicativeGroup k, X] : multiplicativeGroup k ⊗ X ⟶ X).left
      (snd (multiplicativeGroup k) X).left 1).hom ≫ globalSMul _ (gmCharacter X (-w)) := by
  refine Eq.trans ?_ (unitTwist_hom_mul _ _ 1 (pullUnit (fst (multiplicativeGroup k) X).left
    (gmUnit k (-w))))
  rw [_root_.one_mul]
  rfl

/-- The weights of the morphisms between two lines, which are functions on `X`. -/
theorem globalSMul_mem_weight_line_iff (a b n : ℤ) (r : Γ(X.left, ⊤)) :
    globalSMul (SheafOfModules.unit X.left.ringCatSheaf) r ∈ (line X a).weight (line X b) n ↔
      (snd (multiplicativeGroup k) X).left.appTop r =
        (γ[multiplicativeGroup k, X] : multiplicativeGroup k ⊗ X ⟶ X).left.appTop r *
          gmCharacter X (n + a - b) := by
  let σ := (γ[multiplicativeGroup k, X] : multiplicativeGroup k ⊗ X ⟶ X).left
  let p := (snd (multiplicativeGroup k) X).left
  let U := (unitTwist σ p 1).hom
  have hc {M : (multiplicativeGroup k ⊗ X).left.Modules}
      (x y : Γ((multiplicativeGroup k ⊗ X).left, ⊤)) :
      globalSMul M x ≫ globalSMul M y = globalSMul M (x * y) := by
    rw [_root_.mul_comm, map_mul]
    rfl
  have hU : globalSMul _ (σ.appTop r) ≫ U = U ≫ globalSMul _ (σ.appTop r) :=
    globalSMul_naturality U (σ.appTop r)
  rw [mem_weight_iff, pullback_map_globalSMul, pullback_map_globalSMul, line_iso_hom,
    line_iso_hom, Category.assoc, Category.assoc, hc, hc]
  change U ≫ _ = globalSMul _ (σ.appTop r) ≫ U ≫ _ ↔ _
  rw [reassoc_of% hU, hc]
  have h₁ : gmCharacter X (-a) * p.appTop r =
      σ.appTop r * (gmCharacter X (-b) * gmCharacter X n) ↔
        p.appTop r = σ.appTop r * gmCharacter X (n + a - b) := by
    have ha : gmCharacter X a * gmCharacter X (-a) = 1 := by
      rw [← gmCharacter_add, add_neg_cancel, gmCharacter_zero]
    have hb : gmCharacter X (n + a - b) =
        gmCharacter X a * (gmCharacter X (-b) * gmCharacter X n) := by
      rw [← gmCharacter_add, ← gmCharacter_add]
      congr 1
      ring
    rw [hb]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · linear_combination gmCharacter X a * h - p.appTop r * ha
    · rw [h]
      linear_combination σ.appTop r * (gmCharacter X (-b) * gmCharacter X n) * ha
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ h₁
  · exact globalSMul_pullback_unit_injective p ((cancel_epi U).1 h)
  · exact congrArg (fun x => U ≫ globalSMul _ x) h

end Weights

section Point

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] ModObj.trivialAction

variable (k : Type u) [CommRing k]

/-- A function on the base that is fixed by multiplication with a nonzero power of the coordinate of
the multiplicative group vanishes. -/
theorem eq_zero_of_eq_mul_gmCoordinate {n : ℤ} (hn : n ≠ 0) {r : Γ(Spec (CommRingCat.of k), ⊤)}
    (h : (multiplicativeGroup k).hom.appTop r =
      (multiplicativeGroup k).hom.appTop r * gmCoordinate k n) : r = 0 := by
  obtain ⟨a, rfl⟩ : ∃ a : k, (Scheme.ΓSpecIso (CommRingCat.of k)).inv a = r :=
    ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).hom r,
      ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of k)).hom_inv_id r⟩
  have h₁ : (multiplicativeGroup k).hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv a) =
      (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial k))).inv (LaurentPolynomial.C a) :=
    appTop_specMap (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k))) a
  have hinj : Function.Injective
      (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial k))).inv.hom :=
    (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial k))).symm.commRingCatIsoToRingEquiv.injective
  rw [h₁, gmCoordinate] at h
  have h₂ : LaurentPolynomial.C a = LaurentPolynomial.C a * LaurentPolynomial.T n :=
    hinj (h.trans (map_mul _ _ _).symm)
  have h₃ : a = 0 := by
    have h₄ := congrArg (fun f : LaurentPolynomial k => f.coeff 0) h₂
    rwa [← LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.C_apply, if_pos rfl,
      AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hn.symm] at h₄
  rw [h₃, map_zero]

/-- On a point every morphism between the lines with the weights `a` and `b` has weight `b - a`. -/
theorem mem_weight_point_iff (a b n : ℤ)
    (f : SheafOfModules.unit (𝟙_ (Over (Spec (CommRingCat.of k)))).left.ringCatSheaf ⟶
      SheafOfModules.unit (𝟙_ (Over (Spec (CommRingCat.of k)))).left.ringCatSheaf) :
    f ∈ (line (𝟙_ (Over (Spec (CommRingCat.of k)))) a).weight (line _ b) n ↔
      (b - a ≠ n → f = 0) := by
  obtain ⟨r, rfl⟩ := eq_globalSMul f
  refine (globalSMul_mem_weight_line_iff (𝟙_ (Over (Spec (CommRingCat.of k)))) a b n r).trans ?_
  let s := (ρ_ (multiplicativeGroup k)).inv.left
  have hs₁ : s.appTop ((snd (multiplicativeGroup k) (𝟙_ (Over (Spec (CommRingCat.of k))))).left.appTop r) =
      (multiplicativeGroup k).hom.appTop r := by
    have h : (ρ_ (multiplicativeGroup k)).inv ≫ snd (multiplicativeGroup k) _ = toUnit _ :=
      toUnit_unique _ _
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← Over.comp_left, h]
    rfl
  have hs₂ (m : ℤ) : s.appTop (gmCharacter (𝟙_ (Over (Spec (CommRingCat.of k)))) m) =
      gmCoordinate k m := by
    rw [gmCharacter, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← Over.comp_left,
      rightUnitor_inv_fst]
    rfl
  refine ⟨fun h hn => ?_, fun h => ?_⟩
  · have h₁ := (congrArg s.appTop h).trans (map_mul _ _ _)
    have hr : r = 0 := eq_zero_of_eq_mul_gmCoordinate k (n := n + a - b) (by omega)
      (hs₁.symm.trans (h₁.trans (congrArg₂ (· * ·) hs₁ (hs₂ _))))
    exact (congrArg (globalSMul _) hr).trans (map_zero _)
  · by_cases hn : b - a = n
    · rw [← hn, show b - a + a - b = 0 by ring, gmCharacter_zero, _root_.mul_one]
      rfl
    · have hr : r = 0 := globalSMul_unit_injective ((h hn).trans (map_zero _).symm)
      rw [hr, map_zero, map_zero, zero_mul]

/-- The endomorphisms of a finite sum of lines on a point with the weights `w i` are graded: they are
matrices, and the matrix entry from `i` to `j` has degree `w j - w i`. -/
noncomputable abbrev gradedRingPoint {I : Type u} [DecidableEq I] [Fintype I] (w : I → ℤ) :
    GradedRing (endWeight fun i => line (𝟙_ (Over (Spec (CommRingCat.of k)))) (w i)) :=
  gradedRingOfWeights _ w fun i j n f => mem_weight_point_iff k (w i) (w j) n f

end Point

section Translation

attribute [local instance] ModObj.regular

/-- A module on a group that is equivariant under translations vanishes if its fibre at the unit does. -/
theorem isZero_of_isZero_unit {S : Scheme.{u}} (G : Over S) [GrpObj G] (E : G.left.Modules)
    (e : SheafEquivariance G G E)
    (h : IsZero ((Scheme.Modules.pullback η[G].left).obj E)) : IsZero E := by
  let j : G ⟶ G ⊗ G := (ρ_ G).inv ≫ G ◁ η[G]
  have h₁ : j ≫ (γ[G, G] : G ⊗ G ⟶ G) = 𝟙 G := by
    change ((ρ_ G).inv ≫ G ◁ η[G]) ≫ μ[G] = 𝟙 G
    rw [Category.assoc, MonObj.mul_one, Iso.inv_hom_id]
  have h₂ : j ≫ snd G G = toUnit G ≫ η[G] := by
    change ((ρ_ G).inv ≫ G ◁ η[G]) ≫ snd G G = _
    rw [Category.assoc, whiskerLeft_snd, ← Category.assoc]
    exact congrArg (· ≫ η[G]) (toUnit_unique _ _)
  have e₁ : E ≅ (Scheme.Modules.pullback (toUnit G).left).obj
      ((Scheme.Modules.pullback η[G].left).obj E) :=
    (pullbackId _).symm.app E ≪≫
      (pullbackCongr (by rw [← Over.comp_left, h₁, Over.id_left])).app E ≪≫
      pullbackIsoComp j.left e.iso ≪≫
      (pullbackCongr (by rw [← Over.comp_left, h₂, Over.comp_left])).app E ≪≫
      (pullbackComp _ _).symm.app E
  exact (Functor.map_isZero _ h).of_iso e₁

/-- The point `2` of the multiplicative group over the rational numbers. -/
noncomputable def pointTwo : Spec (CommRingCat.of ℚ) ⟶ (multiplicativeGroup ℚ).left :=
  Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ (RingHom.id ℚ) (Units.mk0 2 two_ne_zero)))

/-- The skyscraper sheaf at the point `2`. -/
noncomputable def skyscraperTwo : (multiplicativeGroup ℚ).left.Modules :=
  (Scheme.Modules.pushforward pointTwo).obj (SheafOfModules.unit _)

theorem appTop_pointTwo : pointTwo.appTop (gmCoordinate ℚ 1 - 2) = 0 := by
  have h₁ : pointTwo.appTop (gmCoordinate ℚ 1) = 2 := by
    refine (appTop_specMap (CommRingCat.ofHom (LaurentPolynomial.eval₂ (RingHom.id ℚ)
      (Units.mk0 2 two_ne_zero))) (LaurentPolynomial.T 1)).trans ?_
    refine (congrArg _ (LaurentPolynomial.eval₂_T (RingHom.id ℚ) (Units.mk0 2 two_ne_zero) 1)).trans ?_
    rw [zpow_one, Units.val_mk0]
    exact map_ofNat _ 2
  rw [map_sub, h₁, map_ofNat, sub_self]

theorem globalSMul_skyscraperTwo : globalSMul skyscraperTwo (gmCoordinate ℚ 1 - 2) = 0 := by
  refine Scheme.Modules.hom_ext _ _ fun U => ?_
  ext x
  change pointTwo.app U ((multiplicativeGroup ℚ).left.presheaf.map (homOfLE le_top).op
    (gmCoordinate ℚ 1 - 2)) * (show Γ(Spec (CommRingCat.of ℚ), pointTwo ⁻¹ᵁ U) from x) = 0
  have h₁ : pointTwo.app U ((multiplicativeGroup ℚ).left.presheaf.map (homOfLE le_top).op
      (gmCoordinate ℚ 1 - 2)) = 0 := by
    refine (ConcreteCategory.congr_hom (pointTwo.naturality (homOfLE (le_top : U ≤ ⊤)).op)
      (gmCoordinate ℚ 1 - 2)).trans ?_
    refine (congrArg ((Spec (CommRingCat.of ℚ)).presheaf.map
      ((TopologicalSpace.Opens.map pointTwo.base).map (homOfLE le_top)).op) appTop_pointTwo).trans ?_
    exact map_zero _
  rw [h₁, zero_mul]

theorem not_isZero_skyscraperTwo : ¬ IsZero skyscraperTwo := fun h => by
  have h₁ := congrArg (fun f : skyscraperTwo ⟶ skyscraperTwo => f.app ⊤
    (show Γ(skyscraperTwo, ⊤) from (1 : Γ(Spec (CommRingCat.of ℚ), ⊤)))) (h.eq_of_src (𝟙 _) 0)
  have h₂ : (1 : Γ(Spec (CommRingCat.of ℚ), ⊤)) = 0 := h₁
  exact one_ne_zero h₂

/-- Not every module has an equivariant structure: the skyscraper sheaf at the point `2` of the
multiplicative group has none for the action by translation. -/
theorem isEmpty_skyscraperTwo :
    IsEmpty (SheafEquivariance (multiplicativeGroup ℚ) (multiplicativeGroup ℚ) skyscraperTwo) := by
  refine ⟨fun e => not_isZero_skyscraperTwo (isZero_of_isZero_unit _ _ e ?_)⟩
  rw [IsZero.iff_id_eq_zero]
  have h₁ := congrArg (Scheme.Modules.pullback η[multiplicativeGroup ℚ].left).map
    globalSMul_skyscraperTwo
  rw [pullback_map_globalSMul, map_sub, appTop_one_gmCoordinate, map_ofNat, Functor.map_zero] at h₁
  have h₂ : (1 - 2 : Γ((𝟙_ (Over (Spec (CommRingCat.of ℚ)))).left, ⊤)) = -1 := by norm_num
  rw [h₂, map_neg, map_one, neg_eq_zero] at h₁
  exact h₁

end Translation

end ComplementaryLemmas.SheafEquivariance
