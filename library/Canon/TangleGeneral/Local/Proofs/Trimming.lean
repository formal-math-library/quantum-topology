import Canon.CobordismLow.Structured.Proofs.Tower.Robust
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.TwoOutOfSix
import Canon.TangleGeneral.Local.Proofs.Deformations
import Canon.TangleGeneral.Local.Proofs.Subdiagram

/-!
# Trimmings of a diagram of spaces

A trimming of a diagram acts on the simplices of each space by scales, continuous functions of
the parameter with values in `(0, 1]`; in a diagram of families in boxes it shrinks all intervals.
It commutes with the maps of the diagram and with pullbacks, two trimmings are one and the scale
one changes nothing.  Halving is then homotopic to the identity on every subdiagram kept by
trimmings, so it is local.  For a subdiagram `Y` the simplices all whose trimmings by small scales
lie in `Y` are robust, and a subdiagram which all trimmings keep and which is local in `Y` is
local in the union of the robust ones.

This generalises `CobordismLow.Structured.Proofs.Tower.Robust` from trimmed bordisms with fields to
any diagram with trimmings.

## Main definitions

* `TangleGeneral.Local.Trimming F`: trimmings of a diagram, with its pullbacks.
* `TangleGeneral.Local.Trimming.halve`: halving, as a map between subdiagrams.
* `TangleGeneral.Local.Trimming.robust`, `robustUnion`: the robust simplices.

## Main results

* `TangleGeneral.Local.Trimming.isLocal_halve`.
* `TangleGeneral.Local.Trimming.isLocal_le_robustUnion`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism
open CobordismLow.Tower (Scale edgeScale halfScale)

noncomputable section

namespace TangleGeneral.Local

variable {N : ℕ}

/-- Two maps in opposite directions are local when both composites are. -/
theorem IsLocal.of_comp_comp {X Y : Diagram N} {α : X ⟶ Y} {β : Y ⟶ X}
    (h₁ : IsLocal (α ≫ β)) (h₂ : IsLocal (β ≫ α)) : IsLocal α := fun Z hZ ↦ by
  have e₁ := h₁ Z hZ
  have e₂ := h₂ Z hZ
  rw [Canon.mapSpace.precomp_comp] at e₁ e₂
  exact Canon.IsWeakEquivalence.of_comp_comp e₂ e₁

/-- Trimmings of a diagram: pullbacks of the simplices of each space, natural in the index, and
an action of scales on them. -/
structure Trimming (F : Diagram N) where
  /-- The pullbacks on each space. -/
  pullbacks : ∀ K, Pullbacks (F.obj K)
  /-- The simplex trimmed by a scale. -/
  trim : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : ℕ}, Scale l → (F.obj K) _⦋l⦌ → (F.obj K) _⦋l⦌
  /-- Pullbacks commute with the maps of the diagram. -/
  map_pull : ∀ {K K' : (Fin N → SimplexCategory)ᵒᵖ} (g : K ⟶ K') {a b : ℕ}
    (u : C(TopologicalSimplex a, TopologicalSimplex b)) (x : (F.obj K) _⦋b⦌),
    (F.map g).app (op ⦋a⦌) ((pullbacks K).pull u x) =
      (pullbacks K').pull u ((F.map g).app (op ⦋b⦌) x)
  /-- Trimming commutes with the maps of the diagram. -/
  map_trim : ∀ {K K' : (Fin N → SimplexCategory)ᵒᵖ} (g : K ⟶ K') {l : ℕ} (r : Scale l)
    (x : (F.obj K) _⦋l⦌),
    (F.map g).app (op ⦋l⦌) (trim r x) = trim r ((F.map g).app (op ⦋l⦌) x)
  /-- Trimming commutes with pullbacks. -/
  pull_trim : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {a b : ℕ}
    (u : C(TopologicalSimplex a, TopologicalSimplex b)) (r : Scale b) (x : (F.obj K) _⦋b⦌),
    (pullbacks K).pull u (trim r x) = trim (r.comp u) ((pullbacks K).pull u x)
  /-- Trimming twice is trimming by the product. -/
  trim_trim : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : ℕ} (r r' : Scale l) (x : (F.obj K) _⦋l⦌),
    trim r' (trim r x) = trim (r.mul r') x
  /-- The scale one changes nothing. -/
  trim_one : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : ℕ} (x : (F.obj K) _⦋l⦌),
    trim (Scale.one l) x = x

namespace Trimming

variable {F : Diagram N} (T : Trimming F)

/-- Pulling back along the identity changes nothing. -/
theorem pull_id {K : (Fin N → SimplexCategory)ᵒᵖ} {l : ℕ} (x : (F.obj K) _⦋l⦌) :
    (T.pullbacks K).pull (ContinuousMap.id _) x = x := by
  rw [← TopologicalSimplex.map_id, (T.pullbacks K).pull_map]
  simp

/-- Trimming commutes with the simplicial maps. -/
theorem simplicialMap_trim {K : (Fin N → SimplexCategory)ᵒᵖ} {L L' : SimplexCategoryᵒᵖ}
    (f : L ⟶ L') (r : Scale L.unop.len) (x : (F.obj K).obj L) :
    (F.obj K).map f (T.trim r x) =
      T.trim (r.comp (TopologicalSimplex.map f.unop)) ((F.obj K).map f x) := by
  refine Eq.trans ((T.pullbacks K).pull_map (a := L'.unop.len) (b := L.unop.len) f.unop
    (T.trim r x)).symm ?_
  rw [T.pull_trim]
  exact congrArg (T.trim _) ((T.pullbacks K).pull_map (a := L'.unop.len) (b := L.unop.len) f.unop x)

/-- A subdiagram kept by all trimmings. -/
def IsTrimClosed (V : Sub F) : Prop :=
  ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : ℕ} (r : Scale l) {x : (F.obj K) _⦋l⦌},
    V.Mem x → V.Mem (T.trim r x)

/-- Halving, as a map between subdiagrams. -/
def halve (V W : Sub F) (h : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : ℕ} {x : (F.obj K) _⦋l⦌},
    V.Mem x → W.Mem (T.trim (halfScale l) x)) : V.toDiagram ⟶ W.toDiagram where
  app K :=
    { app := fun L ↦ ↾fun x ↦ ⟨T.trim (halfScale L.unop.len) x.1, h x.2⟩
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        Subtype.ext (T.simplicialMap_trim f (halfScale L.unop.len) x.1).symm }
  naturality K K' g := by
    ext L x
    exact Subtype.ext (T.map_trim g (halfScale L.unop.len) x.1).symm

/-- The homotopy of trimming to half the scale. -/
def trimHomotopy (K : (Fin N → SimplexCategory)ᵒᵖ) : F.obj K ⊗ Δ[1] ⟶ F.obj K where
  app L := ↾fun z ↦ T.trim (edgeScale z.2) z.1
  naturality L L' f := ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine Eq.trans ?_ (T.simplicialMap_trim f (edgeScale z.2) z.1).symm
    refine congrArg (fun r : Scale L'.unop.len ↦ T.trim r _) (Subtype.ext ?_)
    ext s
    exact congrArg (fun t ↦ 1 - ((t s : unitInterval) : ℝ) / 2) (edgeParam_map f z.2)

variable {T}

/-- Halving is homotopic to the identity on a subdiagram kept by trimmings. -/
theorem isWeakEquivalence_halve {V : Sub F} (hV : T.IsTrimClosed V)
    (K : (Fin N → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((T.halve V V fun h ↦ hV _ h).app K) := by
  let S := V.set K
  let H : (S : SSet.{0}) ⊗ Δ[1] ⟶ (S : SSet.{0}) :=
    Subfunctor.lift (S.ι ▷ _ ≫ T.trimHomotopy K) (by
      rintro L - ⟨z, rfl⟩
      exact hV (l := L.unop.len) _ z.1.2)
  have hH : H ≫ S.ι = S.ι ▷ _ ≫ T.trimHomotopy K := Subfunctor.lift_ι _ _
  refine (HigherCat.isWeakEquivalence_id _).of_homotopyClass_eq
    (HigherCat.HomotopyClass.mk_eq_of_homotopy
      (f := 𝟙 (S : SSet.{0})) (g := (T.halve V V fun h ↦ hV _ h).app K)
      { h := H
        h₀ := ?_
        h₁ := ?_
        rel := ?_ })
  · rw [← cancel_mono S.ι, Category.assoc, hH, SSet.ι₀_comp_assoc]
    ext L x
    refine Eq.trans (congrArg (fun r ↦ T.trim r x.1) (Subtype.ext ?_)) (T.trim_one x.1)
    ext s
    change 1 - (edgeParam ((SSet.ι₀ : F.obj K ⟶ _).app L x.1).2 s : ℝ) / 2 = 1
    rw [edgeParam_ι₀]
    simp
  · rw [← cancel_mono S.ι, Category.assoc, hH, SSet.ι₁_comp_assoc]
    ext L x
    refine congrArg (fun r ↦ T.trim r x.1) (Subtype.ext ?_)
    ext s
    change 1 - (edgeParam ((SSet.ι₁ : F.obj K ⟶ _).app L x.1).2 s : ℝ) / 2 = 1 / 2
    rw [edgeParam_ι₁]
    norm_num
  · ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- Halving is local on a subdiagram kept by trimmings. -/
theorem isLocal_halve {V : Sub F} (hV : T.IsTrimClosed V) :
    IsLocal (T.halve V V fun h ↦ hV _ h) :=
  isLocal_of_levelwise fun K ↦
    (HigherCat.Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_halve hV K)

variable (T) in
/-- The simplices all whose pullbacks stay in `Y` under trimmings by scales at most `2⁻ʲ`. -/
def robust (Y : Sub F) (j : ℕ) : Sub F :=
  Sub.ofMem
    (fun {K L} x ↦ ∀ {l : ℕ} (u : C(TopologicalSimplex l, TopologicalSimplex L.unop.len))
      (r : Scale l), (∀ s, r.1 s ≤ (1 / 2) ^ j) → Y.Mem (T.trim r ((T.pullbacks K).pull u x)))
    (fun {K L L'} f x h {l} u r hr ↦ by
      rw [show (F.obj K).map f x = (T.pullbacks K).pull (b := L.unop.len)
          (TopologicalSimplex.map (a := L'.unop) (b := L.unop) f.unop) x from
            ((T.pullbacks K).pull_map (a := L'.unop.len) (b := L.unop.len) f.unop x).symm,
        (T.pullbacks K).pull_pull]
      exact h _ r hr)
    fun {K K'} g L x h {l} u r hr ↦ by
      refine (congrArg Y.Mem ?_).mp (Y.mem_app g (h u r hr))
      rw [T.map_trim g r, T.map_pull g u x]

/-- Robustness passes to higher orders. -/
theorem robust_le_succ (Y : Sub F) (j : ℕ) : T.robust Y j ≤ T.robust Y (j + 1) :=
  fun _ _ _ h {_} u r hr ↦ h u r fun s ↦ (hr s).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) j.le_succ)

/-- A robust simplex of order zero is in `Y`. -/
theorem robust_zero_le (Y : Sub F) : T.robust Y 0 ≤ Y := fun K L x h ↦ by
  have := h (ContinuousMap.id _) (Scale.one L.unop.len) fun s ↦ by simp [Scale.one]
  exact (congrArg Y.Mem ((T.trim_one _).trans (T.pull_id (l := L.unop.len) x))).mp this

/-- Trimmings keep the robust simplices. -/
theorem isTrimClosed_robust (Y : Sub F) (j : ℕ) : T.IsTrimClosed (T.robust Y j) :=
  fun {K l} r x h {l'} u r' hr' ↦ by
    refine (congrArg Y.Mem ((congrArg (T.trim r') (T.pull_trim (b := l) u r x)).trans
      (T.trim_trim _ r' _))).mpr (h u _ fun s ↦ le_trans ?_ (hr' s))
    exact mul_le_of_le_one_left (r'.2 s).1.le (r.2 (u s)).2

/-- Halving lowers the order. -/
theorem mem_robust_halve {Y : Sub F} {j : ℕ} {K : (Fin N → SimplexCategory)ᵒᵖ} {l : ℕ}
    {x : (F.obj K) _⦋l⦌} (h : (T.robust Y (j + 1)).Mem x) :
    (T.robust Y j).Mem (T.trim (halfScale l) x) := fun {l'} u r hr ↦ by
  refine (congrArg Y.Mem ((congrArg (T.trim r) (T.pull_trim (b := l) u (halfScale l) x)).trans
    (T.trim_trim _ r _))).mpr (h u _ fun s ↦ ?_)
  change 1 / 2 * r.1 s ≤ _
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left (hr s) (by norm_num)

variable (T) in
/-- The union of the robust simplices of all orders. -/
def robustUnion (Y : Sub F) : Sub F :=
  Sub.iUnion (T.robust Y)

/-- The robust simplices of order zero include locally in all robust ones. -/
theorem isLocal_robust_zero_le (Y : Sub F) :
    IsLocal (Sub.homOfLE
      (show T.robust Y 0 ≤ T.robustUnion Y from fun _ _ _ h ↦ ⟨0, h⟩)) :=
  Sub.isLocal_of_chain _ (robust_le_succ Y) fun j ↦
    IsLocal.of_comp_comp (α := Sub.homOfLE (robust_le_succ Y j))
      (β := T.halve (T.robust Y (j + 1)) (T.robust Y j) fun h ↦ mem_robust_halve h)
      (isLocal_halve (isTrimClosed_robust Y j))
      (isLocal_halve (isTrimClosed_robust Y (j + 1)))

variable {Y Z : Sub F} (hle : Z ≤ Y) (hZ : T.IsTrimClosed Z)
  (hZpull : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l l' : ℕ}
    (u : C(TopologicalSimplex l', TopologicalSimplex l)) {x : (F.obj K) _⦋l⦌},
      Z.Mem x → Z.Mem ((T.pullbacks K).pull u x))
  (hpull : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l l' : ℕ}
    (u : C(TopologicalSimplex l', TopologicalSimplex l)) {x : (F.obj K) _⦋l⦌},
      Y.Mem x → Y.Mem ((T.pullbacks K).pull u x))
  (htrim : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : ℕ} (r : Scale l) {x : (F.obj K) _⦋l⦌},
    (∀ s, r.1 s < 1) → Y.Mem x → Y.Mem (T.trim r x))

include hle hZ hZpull in
/-- A subdiagram of `Y` kept by trimmings and pullbacks is robust. -/
theorem le_robust_zero : Z ≤ T.robust Y 0 :=
  fun _ L _ h {_} u r _ ↦ hle _ (hZ r (hZpull (l := L.unop.len) u h))

include hle hZ hZpull in
/-- A subdiagram of `Y` kept by trimmings and pullbacks lies in the robust union. -/
theorem le_robustUnion : Z ≤ T.robustUnion Y :=
  fun _ _ _ h ↦ ⟨0, le_robust_zero hle hZ hZpull _ h⟩

include hpull htrim in
/-- A halved member of `Y` is robust. -/
theorem mem_robust_halve_zero {K : (Fin N → SimplexCategory)ᵒᵖ} {l : ℕ} {x : (F.obj K) _⦋l⦌}
    (h : Y.Mem x) : (T.robust Y 0).Mem (T.trim (halfScale l) x) := fun {l'} u r _ ↦ by
  refine (congrArg Y.Mem ((congrArg (T.trim r) (T.pull_trim (b := l) u (halfScale l) x)).trans
    (T.trim_trim _ r _))).mpr (htrim _ (fun s ↦ ?_) (hpull (l := l) u h))
  change 1 / 2 * r.1 s < 1
  linarith [(r.2 s).2]

include hpull htrim in
/-- **Robust simplices.** When trimmings below one keep `Y`, and all trimmings keep a local
subdiagram of it, this subdiagram includes locally in the union of the robust ones. -/
theorem isLocal_le_robustUnion (hloc : IsLocal (Sub.homOfLE hle)) :
    IsLocal (Sub.homOfLE (le_robustUnion hle hZ hZpull)) := by
  let i := Sub.homOfLE (robust_zero_le (T := T) Y)
  let τ : Y.toDiagram ⟶ (T.robust Y 0).toDiagram :=
    T.halve Y (T.robust Y 0) fun h ↦ mem_robust_halve_zero hpull htrim h
  have hY : IsLocal (τ ≫ i) :=
    IsLocal.of_square (a := T.halve Z Z fun h ↦ hZ _ h) (v := Sub.homOfLE hle)
      (u := Sub.homOfLE hle) rfl hloc hloc (isLocal_halve hZ)
  have hi : IsLocal i :=
    IsLocal.of_comp_comp (show IsLocal (i ≫ τ) from isLocal_halve (isTrimClosed_robust Y 0)) hY
  have hzero : IsLocal (Sub.homOfLE (le_robust_zero hle hZ hZpull)) :=
    hi.of_comp_right (by rw [Sub.homOfLE_comp]; exact hloc)
  have := hzero.comp (isLocal_robust_zero_le Y)
  rwa [Sub.homOfLE_comp] at this

end Trimming

end TangleGeneral.Local
