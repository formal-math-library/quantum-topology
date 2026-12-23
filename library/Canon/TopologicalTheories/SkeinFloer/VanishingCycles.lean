/-
Vanishing cycles twisted by a double cover of square roots.
-/
import Canon.TopologicalTheories.SkeinFloer.CochainSheaf
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Twisted sheaves of vanishing cycles

For `f : U → ℂ`, vanishing on the subspace `i : P → U`, the nearby cycles are `i⁻¹ Rπ_* π⁻¹ k`,
`π` the cover of `{f ≠ 0}` pulled back by the exponential, and the vanishing cycles are the cone of
the comparison `i⁻¹ k → i⁻¹ Rπ_* π⁻¹ k`.  A nowhere zero `φ : U → ℂ` has the double cover of its
square roots; the local system of this cover is tensored in by taking, in the cochains of the
pulled back covers, the part which is odd for the change of sign of the root.

## Main definitions

* `FarTopology.SkeinFloer.twistedVanishingCycles k f φ i n`: the complex on `P`, shifted by `n - 1`.
* `FarTopology.SkeinFloer.twistedVanishingCyclesPullback`: its functoriality in the data.
-/

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace FarTopology.SkeinFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable (k : Type) [Field k] {U U' P P' : TopCat.{0}}

/-- The double cover of the square roots of `φ`, as a space over `U`. -/
def sqrtCover (φ : U → ℂ) : Over U :=
  Over.mk (Y := TopCat.of {p : ↑U × ℂ // p.2 ^ 2 = φ p.1})
    (TopCat.ofHom ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩)

/-- The pullback of the double cover of `φ` to the cover `exp w = f` of the non-zero locus
of `f`. -/
def logSqrtCover (f φ : U → ℂ) : Over U :=
  Over.mk (Y := TopCat.of {p : ↑U × ℂ × ℂ // p.2.1 ^ 2 = φ p.1 ∧ Complex.exp p.2.2 = f p.1})
    (TopCat.ofHom ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩)

/-- The projection of the pulled back cover to the double cover. -/
def logProjection (f φ : U → ℂ) : logSqrtCover f φ ⟶ sqrtCover φ :=
  Over.homMk (TopCat.ofHom ⟨fun p => ⟨(p.1.1, p.1.2.1), p.2.1⟩, by fun_prop⟩)

/-- The change of sign of the square root. -/
def sqrtDeck (φ : U → ℂ) : sqrtCover φ ⟶ sqrtCover φ :=
  Over.homMk (TopCat.ofHom ⟨fun p => ⟨(p.1.1, -p.1.2), by simpa using p.2⟩, by fun_prop⟩)

/-- The change of sign of the square root on the pulled back cover. -/
def logSqrtDeck (f φ : U → ℂ) : logSqrtCover f φ ⟶ logSqrtCover f φ :=
  Over.homMk (TopCat.ofHom ⟨fun p => ⟨(p.1.1, -p.1.2.1, p.1.2.2), by simpa using p.2⟩,
    by fun_prop⟩)

/-- The projection commutes with the changes of sign. -/
theorem logSqrtDeck_comp_logProjection (f φ : U → ℂ) :
    logSqrtDeck f φ ≫ logProjection f φ = logProjection f φ ≫ sqrtDeck φ :=
  rfl

section Odd

variable {C D : Type*} [Category C] [Category D] [Abelian D] (A : Cᵒᵖ ⥤ D)

/-- The odd part of the value at `q` under the involution `τ`: the kernel of `1 + τ*`. -/
abbrev oddPart (q : C) (τ : q ⟶ q) : D :=
  kernel (𝟙 (A.obj (op q)) + A.map τ.op)

/-- A map commuting with the involutions maps odd parts to odd parts. -/
def oddPartMap {q q' : C} {τ : q ⟶ q} {τ' : q' ⟶ q'} (h : q' ⟶ q) (w : τ' ≫ h = h ≫ τ) :
    oddPart A q τ ⟶ oddPart A q' τ' :=
  kernel.map _ _ (A.map h.op) (A.map h.op) (by
    rw [Preadditive.add_comp, Preadditive.comp_add, Category.id_comp, Category.comp_id,
      ← A.map_comp, ← A.map_comp, ← op_comp, ← op_comp, w])

variable {C' D' : Type*} [Category C'] [Category D'] [Abelian D'] (A' : C'ᵒᵖ ⥤ D')
  (F : C' ⥤ C) (L : D ⥤ D') [L.Additive] (Γ : F.op ⋙ A ⋙ L ⟶ A')

/-- The map of odd parts induced by a map which commutes with the involutions and a natural
comparison of the two functors. -/
def oddPartBaseChange {q : C} {τ : q ⟶ q} {q' : C'} {τ' : q' ⟶ q'} (h : F.obj q' ⟶ q)
    (w : F.map τ' ≫ h = h ≫ τ) : L.obj (oddPart A q τ) ⟶ oddPart A' q' τ' :=
  kernel.lift _ (L.map (kernel.ι _) ≫ L.map (A.map h.op) ≫ Γ.app (op q')) (by
    have n := Γ.naturality τ'.op
    simp only [Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op] at n
    have e : L.map (A.map h.op) ≫ Γ.app (op q') ≫ A'.map τ'.op =
        L.map (A.map τ.op ≫ A.map h.op) ≫ Γ.app (op q') := by
      rw [← n, ← L.map_comp_assoc, ← A.map_comp, ← op_comp, w, op_comp, A.map_comp]
    have z : L.map (kernel.ι (𝟙 (A.obj (op q)) + A.map τ.op)) ≫
        (L.map (A.map h.op) + L.map (A.map τ.op ≫ A.map h.op)) = 0 := by
      rw [← L.map_add, ← L.map_comp,
        show A.map h.op + A.map τ.op ≫ A.map h.op = (𝟙 _ + A.map τ.op) ≫ A.map h.op by
          rw [Preadditive.add_comp, Category.id_comp],
        kernel.condition_assoc, zero_comp, L.map_zero]
    rw [Category.assoc, Category.assoc, Preadditive.comp_add, Category.comp_id,
      Preadditive.comp_add, e, ← Preadditive.add_comp, ← Category.assoc, z, zero_comp])

/-- The base change of odd parts commutes with maps of odd parts. -/
theorem oddPartBaseChange_naturality {q r : C} {τ : q ⟶ q} {σ : r ⟶ r} {q' r' : C'}
    {τ' : q' ⟶ q'} {σ' : r' ⟶ r'} (h : F.obj q' ⟶ q) (w : F.map τ' ≫ h = h ≫ τ)
    (h' : F.obj r' ⟶ r) (w' : F.map σ' ≫ h' = h' ≫ σ) (p : r ⟶ q) (wp : σ ≫ p = p ≫ τ)
    (p' : r' ⟶ q') (wp' : σ' ≫ p' = p' ≫ τ') (hp : F.map p' ≫ h = h' ≫ p) :
    oddPartBaseChange A A' F L Γ h w ≫ oddPartMap A' p' wp' =
      L.map (oddPartMap A p wp) ≫ oddPartBaseChange A A' F L Γ h' w' := by
  have n := Γ.naturality p'.op
  simp only [Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op] at n
  rw [← cancel_mono (kernel.ι _)]
  simp only [oddPartBaseChange, oddPartMap, kernel.map, Category.assoc, kernel.lift_ι,
    kernel.lift_ι_assoc]
  rw [← n, ← L.map_comp_assoc (A.map h.op), ← A.map_comp, ← op_comp, hp, op_comp, A.map_comp,
    L.map_comp_assoc, ← L.map_comp_assoc (kernel.lift _ _ _), kernel.lift_ι, L.map_comp_assoc]

end Odd

/-- The inverse image to `P` of the complexes of cochains of the spaces over `U`. -/
def restrictedCochains (i : P ⟶ U) : (Over U)ᵒᵖ ⥤ CochainComplex (P.Sheaf (ModuleCat.{0} k)) ℤ :=
  cochainSheaf k U ⋙ (TopCat.Sheaf.pullback (ModuleCat.{0} k) i).mapHomologicalComplex _

/-- The comparison of the restricted cochain complexes along a commutative square of bases. -/
def restrictedCochainsPullback {i : P ⟶ U} {i' : P' ⟶ U'} {j : P' ⟶ P} {G : U' ⟶ U}
    (h : j ≫ i = i' ≫ G) :
    (Over.map G).op ⋙ restrictedCochains k i ⋙
        (TopCat.Sheaf.pullback (ModuleCat.{0} k) j).mapHomologicalComplex _ ⟶
      restrictedCochains k i' :=
  Functor.whiskerLeft ((Over.map G).op ⋙ cochainSheaf k U) (pullbackSquareIso k h).hom ≫
    Functor.whiskerRight (cochainSheafPullback k G)
      ((TopCat.Sheaf.pullback (ModuleCat.{0} k) i').mapHomologicalComplex _)

/-- The comparison from the twisted constant sheaf on `P` to the twisted nearby cycles of `f`. -/
def twistedNearbyComparison (f φ : U → ℂ) (i : P ⟶ U) :
    oddPart (restrictedCochains k i) (sqrtCover φ) (sqrtDeck φ) ⟶
      oddPart (restrictedCochains k i) (logSqrtCover f φ) (logSqrtDeck f φ) :=
  oddPartMap _ (logProjection f φ) (logSqrtDeck_comp_logProjection f φ)

/-- The perverse sheaf of vanishing cycles of `f`, twisted by the double cover of square roots of
`φ`, on the subspace `i : P → U`, as a complex of sheaves: the cone of the comparison
`i⁻¹ L → i⁻¹ Rπ_* π⁻¹ L`, shifted by `n - 1`, where `π` is the pull-back to `U` by `f` of the
exponential cover of `ℂ ∖ {0}` and `L` the rank one local system of the double cover `s ^ 2 = φ`.
Both terms are sheafified singular cochains, `L` being the part odd under `s ↦ -s`.  For `n` the
complex dimension of `U` this is `φ_f[-1] (L[n])` on the critical points with critical value `0`.

See more: abouzaid-manolescu-sheaf-theoretic-model p.24
See more: abouzaid-manolescu-sheaf-theoretic-model p.25
See more: abouzaid-manolescu-sheaf-theoretic-model p.26
Convention: the coefficients are a field in place of the integers; derived direct images of constant sheaves are computed by sheafified singular cochains; `f` is meant to vanish on `P` (one critical value at a time) and `φ` to be continuous and nowhere zero; `n` is any integer. -/
def twistedVanishingCycles (f φ : U → ℂ) (i : P ⟶ U) (n : ℤ) :
    CochainComplex (P.Sheaf (ModuleCat.{0} k)) ℤ :=
  (CochainComplex.mappingCone (twistedNearbyComparison k f φ i))⟦n - 1⟧

/-- The map of double covers over a map of bases which preserves `φ`. -/
def sqrtCoverMap (G : U' ⟶ U) {φ : U → ℂ} {φ' : U' → ℂ} (hφ : ∀ u, φ' u = φ (G u)) :
    (Over.map G).obj (sqrtCover φ') ⟶ sqrtCover φ :=
  Over.homMk (TopCat.ofHom ⟨fun p => ⟨(G p.1.1, p.1.2), p.2.trans (hφ _)⟩, by fun_prop⟩)

/-- The map of pulled back covers over a map of bases which preserves `f` and `φ`. -/
def logSqrtCoverMap (G : U' ⟶ U) {f φ : U → ℂ} {f' φ' : U' → ℂ}
    (hf : ∀ u, f' u = f (G u)) (hφ : ∀ u, φ' u = φ (G u)) :
    (Over.map G).obj (logSqrtCover f' φ') ⟶ logSqrtCover f φ :=
  Over.homMk (TopCat.ofHom
    ⟨fun p => ⟨(G p.1.1, p.1.2.1, p.1.2.2), p.2.1.trans (hφ _), p.2.2.trans (hf _)⟩, by fun_prop⟩)

section Pullback

variable {i : P ⟶ U} {i' : P' ⟶ U'} {j : P' ⟶ P} {G : U' ⟶ U}

/-- Pullback of odd cochains of the double covers. -/
def sqrtBaseChange (h : j ≫ i = i' ≫ G) {φ : U → ℂ} {φ' : U' → ℂ}
    (hφ : ∀ u, φ' u = φ (G u)) :
    ((TopCat.Sheaf.pullback (ModuleCat.{0} k) j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (oddPart (restrictedCochains k i) (sqrtCover φ) (sqrtDeck φ)) ⟶
      oddPart (restrictedCochains k i') (sqrtCover φ') (sqrtDeck φ') :=
  oddPartBaseChange (restrictedCochains k i) (restrictedCochains k i') (Over.map G)
    ((TopCat.Sheaf.pullback (ModuleCat.{0} k) j).mapHomologicalComplex (ComplexShape.up ℤ))
    (restrictedCochainsPullback k h) (q := sqrtCover φ) (τ := sqrtDeck φ) (q' := sqrtCover φ')
    (τ' := sqrtDeck φ') (sqrtCoverMap G hφ) (Over.OverMorphism.ext rfl)

/-- Pullback of odd cochains of the pulled back covers. -/
def logSqrtBaseChange (h : j ≫ i = i' ≫ G) {f φ : U → ℂ} {f' φ' : U' → ℂ}
    (hf : ∀ u, f' u = f (G u)) (hφ : ∀ u, φ' u = φ (G u)) :
    ((TopCat.Sheaf.pullback (ModuleCat.{0} k) j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (oddPart (restrictedCochains k i) (logSqrtCover f φ) (logSqrtDeck f φ)) ⟶
      oddPart (restrictedCochains k i') (logSqrtCover f' φ') (logSqrtDeck f' φ') :=
  oddPartBaseChange (restrictedCochains k i) (restrictedCochains k i') (Over.map G)
    ((TopCat.Sheaf.pullback (ModuleCat.{0} k) j).mapHomologicalComplex (ComplexShape.up ℤ))
    (restrictedCochainsPullback k h) (q := logSqrtCover f φ) (τ := logSqrtDeck f φ)
    (q' := logSqrtCover f' φ') (τ' := logSqrtDeck f' φ') (logSqrtCoverMap G hf hφ)
    (Over.OverMorphism.ext rfl)

/-- Pullback of odd cochains commutes with the nearby comparisons. -/
theorem twistedNearbyComparison_baseChange (h : j ≫ i = i' ≫ G) {f φ : U → ℂ} {f' φ' : U' → ℂ}
    (hf : ∀ u, f' u = f (G u)) (hφ : ∀ u, φ' u = φ (G u)) :
    ((TopCat.Sheaf.pullback (ModuleCat.{0} k) j).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (twistedNearbyComparison k f φ i) ≫ logSqrtBaseChange k h hf hφ =
      sqrtBaseChange k h hφ ≫ twistedNearbyComparison k f' φ' i' :=
  (oddPartBaseChange_naturality (restrictedCochains k i) (restrictedCochains k i') (Over.map G)
    ((TopCat.Sheaf.pullback (ModuleCat.{0} k) j).mapHomologicalComplex (ComplexShape.up ℤ))
    (restrictedCochainsPullback k h) (sqrtCoverMap G hφ) (Over.OverMorphism.ext rfl)
    (logSqrtCoverMap G hf hφ) (Over.OverMorphism.ext rfl) (logProjection f φ)
    (logSqrtDeck_comp_logProjection f φ) (logProjection f' φ')
    (logSqrtDeck_comp_logProjection f' φ') (Over.OverMorphism.ext rfl)).symm

/-- The twisted vanishing cycles are functorial: a map `G : U' → U` with `f' = f ∘ G` and
`φ' = φ ∘ G` which carries `P'` to `P` gives a map from the inverse image of those of `f` on `P`
to those of `f'` on `P'`, the pullback of cochains. -/
def twistedVanishingCyclesPullback (h : j ≫ i = i' ≫ G) {f φ : U → ℂ} {f' φ' : U' → ℂ}
    (hf : ∀ u, f' u = f (G u)) (hφ : ∀ u, φ' u = φ (G u)) (n : ℤ) :
    ((TopCat.Sheaf.pullback (ModuleCat.{0} k) j).mapHomologicalComplex _).obj
        (twistedVanishingCycles k f φ i n) ⟶
      twistedVanishingCycles k f' φ' i' n :=
  (((TopCat.Sheaf.pullback (ModuleCat.{0} k) j).mapHomologicalComplex
      (ComplexShape.up ℤ)).commShiftIso (n - 1)).hom.app _ ≫
    ((CochainComplex.mappingCone.mapHomologicalComplexIso (twistedNearbyComparison k f φ i)
        (TopCat.Sheaf.pullback (ModuleCat.{0} k) j)).hom ≫
      CochainComplex.mappingCone.map _ (twistedNearbyComparison k f' φ' i')
        (sqrtBaseChange k h hφ) (logSqrtBaseChange k h hf hφ)
        (twistedNearbyComparison_baseChange k h hf hφ))⟦n - 1⟧'

end Pullback

end FarTopology.SkeinFloer

end
