import Canon.AlgebraicTopology.Bordism.MadsenTillmann.Orientation
import Canon.AlgebraicTopology.Bordism.MadsenTillmann.Orientation.Sanity

open CategoryTheory PointedTopCat unitInterval KTheory Manifold

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.Bordism.MadsenTillmann.Orientation

/-- The reparametrisation `stretch t s = min ((1 + t) s, 1)` of `I`, from `s` (`t = 0`)
to the one used by `γ.trans (refl _)` (`t = 1`). -/
def stretch (t s : I) : I :=
  ⟨min ((1 + (t : ℝ)) * s) 1,
    le_min (mul_nonneg (add_nonneg zero_le_one t.2.1) s.2.1) zero_le_one, min_le_right _ _⟩

lemma continuous_stretch : Continuous fun q : I × I => stretch q.1 q.2 :=
  Continuous.subtype_mk (((continuous_const.add (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_subtype_val.comp continuous_snd)).min continuous_const) _

lemma stretch_zero_left (s : I) : stretch 0 s = s :=
  Subtype.ext (by simp [stretch, s.2.2])

lemma stretch_zero_right (t : I) : stretch t 0 = 0 :=
  Subtype.ext (by simp [stretch])

lemma stretch_one_right (t : I) : stretch t 1 = 1 :=
  Subtype.ext (by simp [stretch, t.2.1])

/-- The loop `s ↦ γ (stretch t s)`. -/
def stretchPath {X : Type} [TopologicalSpace X] {x : X} (t : I) (γ : Path x x) : Path x x where
  toFun s := γ (stretch t s)
  continuous_toFun := γ.continuous.comp (continuous_stretch.comp (Continuous.prodMk_right t))
  source' := by simp [stretch_zero_right]
  target' := by simp [stretch_one_right]

lemma continuous_stretchPath {X : Type} [TopologicalSpace X] {x : X} :
    Continuous fun q : I × Path x x => stretchPath q.1 q.2 := by
  refine Path.continuous_uncurry_iff.1 ?_
  exact continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
    (continuous_stretch.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))

lemma stretchPath_zero {X : Type} [TopologicalSpace X] {x : X} (γ : Path x x) :
    stretchPath 0 γ = γ :=
  Path.ext (funext fun s => by simp [stretchPath, stretch_zero_left])

lemma stretchPath_one {X : Type} [TopologicalSpace X] {x : X} (γ : Path x x) :
    stretchPath 1 γ = γ.trans (Path.refl x) := by
  refine Path.ext (funext fun s => ?_)
  simp only [stretchPath, Path.coe_mk_mk, Path.trans_apply, Path.refl_apply]
  split_ifs with h
  · congr 1
    refine Subtype.ext ?_
    simp only [stretch, Set.Icc.coe_one]
    rw [min_eq_left (by linarith)]
    ring
  · have h1 : stretch 1 s = 1 := Subtype.ext (by
      simp only [stretch, Set.Icc.coe_one]
      exact min_eq_right (by linarith))
    simp [h1]

variable {d : ℕ} {T : GrassmannTower.{0} d} {B : Type} [TopologicalSpace B]
  {Y : LoopSequence.{0} ⊤}

/-- The reduction `σ̄ = σ` of a Thom map `σ : MTξ ∧ B₊ → Y` already reduced at `b₀`: the splitting
`σ ≃ σ̄ + σ|_{b₀} = σ + *` is the right-unit homotopy of loop concatenation, levelwise.
Partial construction, hypothesis-form, not an inhabitant. It takes `σ` already reduced at `b₀`
(the hypothesis `h`) and returns `σ̄ = σ`. -/
def reductionOfReduced (sym : T.ThomMap B Y 0) (b₀ : B) (h : sym.IsReduced b₀) :
    sym.Reduction b₀ where
  bar := sym
  isReduced := h
  split p := by
    set e := Y.iso (0 + p) le_top
    let f : C((Y.obj ⟨0 + p, le_top⟩).right, Path (Y.obj ⟨0 + p + 1, le_top⟩).pt
      (Y.obj ⟨0 + p + 1, le_top⟩).pt) := e.hom.right.hom
    have hinv : ∀ y, e.inv.right.hom (f y) = y := fun y => by
      change ((e.hom ≫ e.inv).right).hom y = y
      rw [e.hom_inv_id]
      rfl
    have hpt : f (Y.obj ⟨0 + p, le_top⟩).pt = Path.refl _ :=
      ConcreteCategory.congr_hom (Under.w e.hom) PUnit.unit
    refine ⟨{ toFun := fun q => e.inv.right.hom (stretchPath q.1 (f (sym.app p q.2)))
              continuous_toFun := e.inv.right.hom.continuous.comp (continuous_stretchPath.comp
                (continuous_fst.prodMk (f.continuous.comp ((sym.app p).continuous.comp
                  continuous_snd))))
              map_zero_left := fun z => ?_
              map_one_left := fun z => ?_ }⟩
    · simp only [stretchPath_zero]
      exact hinv _
    · simp only [stretchPath_one]
      have hz : sym.app p (z.1, b₀) = (Y.obj ⟨0 + p, le_top⟩).pt := h p z.1
      change e.inv.right.hom _ = e.inv.right.hom _
      congr 1
      change _ = (f (sym.app p z)).trans (f (sym.app p (z.1, b₀)))
      rw [hz, hpt]

end QT.Witnesses.AlgebraicTopology.Bordism.MadsenTillmann.Orientation

