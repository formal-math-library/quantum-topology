/-
Tests for the total space of a sum of tautological lines over the projective line.
-/
import Canon.AlgebraicGeometry.AlgebraicCycle.KTheory
import Canon.AlgebraicGeometry.GromovWitten.ResolvedConifold
import Canon.AlgebraicGeometry.GromovWitten.TautologicalPullback.Sanity
import Canon.Lemmas.StatementNotions.GromovWitten.TautologicalSpace

/-!
# Tests for the total space of a sum of tautological lines

A map to the total space is a family of sections of the pulled back tautological line, so the line
has only its zero section there.  The space is a vector bundle, it maps to the singular conifold,
and for two summands it is glued as the toric threefold `GromovWitten.resolvedConifold`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Limits GromovWitten
open ClassicalLanglands (restrictFun restrictFun_restrictFun restrictFun_self cocycleFormValue
  cocycleFormValue_spec)

namespace StatementNotions.GromovWitten.TautologicalSpaceSanity

open tautologicalSpace

variable (k : Type) [Field k] (n : Type)

/-- **The universal property**: over a map `φ` to the line, the maps to the total space are the
families of sections of `φ^* O(-1)`, one for each summand. -/
theorem existsUnique_lift (T : Over (projectiveLine k).left)
    (v : n → Γ(pullbackTautologicalLine T.hom, ⊤)) :
    ∃! ψ : T ⟶ tautologicalSpace k n, ∀ l, fibreSection ψ l = v l :=
  existsUnique_hom T v

/-- The line lies in the total space in exactly one way, as the zero section: `O(-1)^n` has no other
section. -/
theorem existsUnique_section : ∃! s : (projectiveLine k).left ⟶ (tautologicalSpace k n).left,
    s ≫ (tautologicalSpace k n).hom = 𝟙 _ := by
  obtain ⟨ψ, -, hψ⟩ := existsUnique_hom (n := n) (Over.mk (𝟙 (projectiveLine k).left)) 0
  refine ⟨ψ.left, Over.w ψ, fun s hs => ?_⟩
  exact congrArg (fun f => f.left) (hψ (Over.homMk s hs) fun l =>
    TautologicalPullbackSanity.eq_zero_id k _)

/-- Without summands the total space is the line itself. -/
theorem isIso_hom [IsEmpty n] : IsIso (tautologicalSpace k n).hom := by
  obtain ⟨ψ, -, -⟩ := existsUnique_hom (n := n) (Over.mk (𝟙 (projectiveLine k).left)) 0
  refine ⟨ψ.left, ?_, Over.w ψ⟩
  exact congrArg (fun f => f.left) (hom_ext fun l => isEmptyElim l :
    Over.homMk ((tautologicalSpace k n).hom ≫ ψ.left) (by
      rw [Category.assoc]; exact (congrArg (_ ≫ ·) (Over.w ψ)).trans (Category.comp_id _)) =
      𝟙 (tautologicalSpace k n))

/-- The trivialisation over a standard chart. -/
def trivialisation (i : Fin 2) :
    ((tautologicalSpace k n).hom ⁻¹ᵁ standardChart k i).toScheme ≅ 𝔸(n; standardChart k i) :=
  IsOpenImmersion.isoOfRangeEq (Scheme.Opens.ι _) (chart k n i) (by
    rw [Scheme.Opens.range_ι, preimage_standardChart]
    rfl)

theorem trivialisation_hom_chart (i : Fin 2) : (trivialisation k n i).hom ≫ chart k n i =
    ((tautologicalSpace k n).hom ⁻¹ᵁ standardChart k i).ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

/-- The coordinates of the trivialisation are the fibre coordinates. -/
theorem topIso_trivialisation_coord (i : Fin 2) (l : n) :
    ((tautologicalSpace k n).hom ⁻¹ᵁ standardChart k i).topIso.hom
      ((trivialisation k n i).hom.appTop (AffineSpace.coord _ l)) = fibreCoordinate k n i l := by
  refine (existsUnique_fibreCoordinate k n i l).unique ?_ (chart_fibreCoordinate k n i l)
  have e : (trivialisation k n i).inv ≫ ((tautologicalSpace k n).hom ⁻¹ᵁ standardChart k i).ι =
      chart k n i := by rw [← trivialisation_hom_chart, Iso.inv_hom_id_assoc]
  have h : ⊤ ≤ ((tautologicalSpace k n).hom ⁻¹ᵁ standardChart k i).ι ⁻¹ᵁ
      ((tautologicalSpace k n).hom ⁻¹ᵁ standardChart k i) := fun x _ => x.2
  rw [← appLE_appLE (trivialisation k n i).inv _ e h le_top]
  have h1 (x) : ((tautologicalSpace k n).hom ⁻¹ᵁ standardChart k i).ι.appLE _ ⊤ h
      (((tautologicalSpace k n).hom ⁻¹ᵁ standardChart k i).topIso.hom x) = x := by
    refine ConcreteCategory.congr_hom (?_ : ((tautologicalSpace k n).hom ⁻¹ᵁ
      standardChart k i).topIso.hom ≫ Scheme.Hom.appLE _ _ ⊤ h = 𝟙 _) x
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_hom]
    exact ((tautologicalSpace k n).left.presheaf.map_comp _ _).symm.trans
      ((tautologicalSpace k n).left.presheaf.map_id _)
  have h2 (x) : (trivialisation k n i).inv.appTop ((trivialisation k n i).hom.appTop x) = x := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
    rfl
  rw [h1]
  exact (ConcreteCategory.congr_hom (Scheme.Hom.appLE_eq_app (trivialisation k n i).inv
    (U := ⊤)) _).trans (h2 _)

/-- **The total space is a vector bundle** over the line. -/
def vectorBundle (r : ℕ) : Scheme.GeometricVectorBundle (projectiveLine k).left r where
  Y := (tautologicalSpace k (ULift (Fin r))).left
  π := (tautologicalSpace k (ULift (Fin r))).hom
  ι := Fin 2
  U := standardChart k
  mem_U x := by
    have := (iSup_standardChart_eq_top k).ge (TopologicalSpace.Opens.mem_top x)
    exact TopologicalSpace.Opens.mem_iSup.1 this
  triv := trivialisation k _
  triv_over i := by
    rw [← cancel_mono (standardChart k i).ι, Category.assoc, ← chart_hom,
      reassoc_of% trivialisation_hom_chart, morphismRestrict_ι]
  linear i j l := by
    classical
    refine ⟨Pi.single l (restrictFun inf_le_left (coordinateRatio k i j)), ?_⟩
    rw [topIso_trivialisation_coord, Finset.sum_eq_single l]
    · rw [topIso_trivialisation_coord]
      refine (fibreCoordinate_eq k _ l i j inf_le_left inf_le_right).trans ?_
      rw [Pi.single_eq_same]
      refine congrArg (· * _) ((restrictFun_tautologicalTransition _ i j inf_le_left
        inf_le_right).trans ?_)
      rw [← Scheme.Hom.appLE_eq_app, ← Scheme.Hom.appLE_eq_app, restrictFun_appLE]
      exact (appLE_restrictFun (tautologicalSpace k _).hom
        (inf_le_left : standardChart k i ⊓ standardChart k j ≤ standardChart k i)
        (W := (tautologicalSpace k (ULift (Fin r))).hom ⁻¹ᵁ (standardChart k i ⊓ standardChart k j))
        le_rfl (coordinateRatio k i j)).symm
    · intro m _ hm
      rw [Pi.single_eq_of_ne hm, map_zero, zero_mul]
    · simp

/-- Functions on the total space that agree over both standard charts are equal. -/
theorem eq_of_restrictFun_eq {a b : Γ((tautologicalSpace k n).left, ⊤)} (h : ∀ i : Fin 2,
    restrictFun (le_top : (tautologicalSpace k n).hom ⁻¹ᵁ standardChart k i ≤ ⊤) a =
      restrictFun (le_top : (tautologicalSpace k n).hom ⁻¹ᵁ standardChart k i ≤ ⊤) b) : a = b :=
  (tautologicalSpace k n).left.sheaf.eq_of_locally_eq' (fun i => (tautologicalSpace k n).hom ⁻¹ᵁ
    standardChart k i) ⊤ (fun i => homOfLE le_top)
    (iSup_preimage_standardChart (tautologicalSpace k n).hom).ge a b h

/-- **The conifold**: the coordinates `u j l` of the vectors of the copies `l` of the tautological
line are functions on the total space with `u 0 l * u 1 m = u 1 l * u 0 m`, which for two copies is
the equation `x y = z w` of the conifold. -/
theorem exists_conifold_functions : ∃ u : Fin 2 → n → Γ((tautologicalSpace k n).left, ⊤),
    (∀ i j l, restrictFun (le_top : (tautologicalSpace k n).hom ⁻¹ᵁ standardChart k i ≤ ⊤) (u j l) =
      (tautologicalSpace k n).hom.app _ (coordinateRatio k i j) * fibreCoordinate k n i l) ∧
      ∀ l m, u 0 l * u 1 m = u 1 l * u 0 m := by
  let p := (tautologicalSpace k n).hom
  let u (j : Fin 2) (l : n) : Γ((tautologicalSpace k n).left, ⊤) :=
    cocycleFormValue (iSup_preimage_standardChart p) (isFormValues_coordinateValue p j)
      (fibreSection (𝟙 (tautologicalSpace k n)) l)
  have hu (i j : Fin 2) (l : n) : restrictFun (le_top : p ⁻¹ᵁ standardChart k i ≤ ⊤) (u j l) =
      p.app _ (coordinateRatio k i j) * fibreCoordinate k n i l := by
    have h := congrArg (restrictFun (le_inf le_top le_rfl : p ⁻¹ᵁ standardChart k i ≤
      ⊤ ⊓ p ⁻¹ᵁ standardChart k i)) (cocycleFormValue_spec (iSup_preimage_standardChart p)
        (isFormValues_coordinateValue p j) (fibreSection (𝟙 (tautologicalSpace k n)) l) i)
    rw [restrictFun_restrictFun, map_mul, restrictFun_restrictFun, restrictFun_self] at h
    refine h.trans ((mul_comm _ _).trans (congrArg (_ * ·) ?_))
    exact (congrArg (restrictFun (le_inf le_top le_rfl : p ⁻¹ᵁ standardChart k i ≤
      ⊤ ⊓ p ⁻¹ᵁ standardChart k i)) (component_fibreSection_id k n i l)).trans
        ((restrictFun_restrictFun _ _ _).trans (restrictFun_self _))
  refine ⟨u, hu, fun l m => eq_of_restrictFun_eq k n fun i => ?_⟩
  rw [map_mul, map_mul, hu, hu, hu, hu]
  ring

/-- The three coordinates of the resolved conifold over a standard chart, in the order of the
vertices of the triangle of `GromovWitten.resolvedConifold`: that of the line and those of the
fibre. -/
def toricCoordinate (i : Fin 2) : Fin 3 → Γ((tautologicalSpace k (Fin 2)).left,
    (tautologicalSpace k (Fin 2)).hom ⁻¹ᵁ standardChart k i) :=
  ![(tautologicalSpace k (Fin 2)).hom.app _ (coordinateRatio k i (i + 1)),
    fibreCoordinate k (Fin 2) i i, fibreCoordinate k (Fin 2) i (i + 1)]

/-- **The total space is the toric threefold** `GromovWitten.resolvedConifold`: on the overlap of
the charts the coordinates of the second one are the monomials in those of the first one whose
exponents express the rays of the first triangle by those of the second one. -/
theorem exists_toric_exponents
    {T : (tautologicalSpace k (Fin 2)).left.Opens}
    (h₀ : T ≤ (tautologicalSpace k (Fin 2)).hom ⁻¹ᵁ standardChart k 0)
    (h₁ : T ≤ (tautologicalSpace k (Fin 2)).hom ⁻¹ᵁ standardChart k 1) :
    ∃ e : Fin 3 → Fin 3 → ℤ,
      (∀ i, (resolvedConifold.vertex (0 : Fin 2) i, (1 : ℤ)) =
        ∑ j, e j i • (resolvedConifold.vertex (1 : Fin 2) j, (1 : ℤ))) ∧
      ∀ j, restrictFun h₁ (toricCoordinate k 1 j) *
          ∏ i, restrictFun h₀ (toricCoordinate k 0 i) ^ (-e j i).toNat =
        ∏ i, restrictFun h₀ (toricCoordinate k 0 i) ^ (e j i).toNat := by
  refine ⟨![![-1, 0, 0], ![1, 0, 1], ![1, 1, 0]], by decide, fun j => ?_⟩
  have hself (i : Fin 2) : coordinateRatio k i i = 1 := coordinateRatio_self_eq_one k i
  have h := restrictFun_app_coordinateRatio_mul (tautologicalSpace k (Fin 2)).hom 1 0 1 h₁ h₀
  rw [hself, map_one, map_one] at h
  have h1 := fibreCoordinate_one k (Fin 2) 1 h₀ h₁
  have h2 := fibreCoordinate_one k (Fin 2) 0 h₀ h₁
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  fin_cases j
  · simpa [toricCoordinate] using h
  · simpa [toricCoordinate] using h1
  · simpa [toricCoordinate] using h2

end StatementNotions.GromovWitten.TautologicalSpaceSanity

end
