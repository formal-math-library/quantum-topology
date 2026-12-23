import Canon.Published2.ManifoldSpace.Cuts
import Canon.Published2.ManifoldSpace.Family.Sanity

/-!
# Tests for spaces of submanifolds with cuts

The parabola is regular at all levels but the height of its lowest point, and chains of levels that
avoid this height are the cuts of its constant family. Over a connected space of parameters two cuts
agree or do not meet, and the face maps leave out cuts.
-/

namespace Published2.ManifoldSpace.CutsSanity

open CategoryTheory Set HigherBord
open scoped Topology

universe u v

section General

variable {V : Type u} {Y : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace Y]
  {n : ℕ∞} {d p : ℕ} {U : Set V} {ξ : Y → Submodule ℝ V} {h : V →ₗ[ℝ] ℝ}
  {G : Subfunctor (structuredFamilies n d U ξ)}
  {P : Type} [TopologicalSpace P]

/-- A closed submanifold `M`, with the identity of `M` as the structure, is a constant family over
each space. -/
theorem isStructuredFamily_const {M : Set V} (hM : IsClosed M) (hd : IsSubmanifold d M) :
    IsStructuredFamily n d univ (fun y : M => tangentSpace M (y : V))
      fun _ : P => {z : V × M | z.1 = z.2} := by
  have hW : Prod.fst '' {z : V × M | z.1 = z.2} = M := by
    ext x
    simp
  refine ⟨fun h₁ h₂ => Subtype.ext (h₁.symm.trans h₂), ?_, ?_, ?_⟩
  · rw [hW]
    cases isEmpty_or_nonempty P
    · exact ⟨isEmptyElim, fun z => isEmptyElim z.1, isEmptyElim⟩
    · exact FamilySanity.isContinuousFamily_const_iff.2 ⟨subset_univ _,
        fun x hx => hM.closure_subset hx.1, hd⟩
  · intro p x y hxy O hO
    obtain rfl : x = y := hxy
    obtain ⟨O', hO', hOO⟩ := mem_nhds_subtype _ _ _ |>.1 hO
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hO'] with z hz y' hy'
    exact hOO (show (y' : V) ∈ O' from hy' ▸ hz)
  · intro p x y hxy
    obtain rfl : x = y := hxy
    rw [hW]

/-- Value. No level asks no condition, and so all closed submanifolds with a structure belong. -/
theorem regularAt_empty :
    regularAt d U ξ h ∅ = {W | IsStructuredFamily ⊤ d U ξ fun _ : Unit => W} :=
  Set.ext fun _ => and_iff_left fun _ _ h0 => h0.elim

/-- Property. Over a connected space of parameters two cuts agree everywhere, or the earlier one is
strictly below the later one everywhere. -/
theorem cut_eq_or_lt [PreconnectedSpace P] (W : CutFamily G h p P) {i j : Fin (p + 1)}
    (hij : i ≤ j) : W.cut i = W.cut j ∨ ∀ s, W.cut i s < W.cut j s := by
  have hc : IsClopen {s | W.cut i s = W.cut j s} :=
    ⟨isClosed_eq (W.continuous_cut i) (W.continuous_cut j), W.isOpen_cut_eq i j⟩
  rcases isClopen_iff.1 hc with h₀ | h₁
  · exact .inr fun s => lt_of_le_of_ne (W.monotone_cut hij s) fun hs => h₀.le hs
  · exact .inl (funext fun s => h₁.ge trivial)

/-- Value. A face map leaves out a cut. -/
theorem δ_cut (i : Fin (p + 2)) (Q : TopCat.{0}ᵒᵖ) (W : CutFamily G h (p + 1) Q.unop)
    (j : Fin (p + 1)) :
    (((cuts G h).δ i).app Q W).cut j = W.cut (i.succAbove j) :=
  rfl

end General

/-- The line has no local equations. -/
theorem isLocalEquation_line (x : ℝ) : IsLocalEquation univ x fun _ => (0 : Fin 0 → ℝ) :=
  ⟨contDiff_const, fun _ => ⟨0, Subsingleton.elim _ _⟩, univ, isOpen_univ, trivial, by simp⟩

/-- Value. All levels of the line are regular. -/
theorem line_mem_regularAt (B : Set ℝ) :
    univ ∈ regularAt 1 univ (fun _ : Unit => ⊤) (LinearMap.id : ℝ →ₗ[ℝ] ℝ) B := by
  have hW : Prod.fst '' (univ : Set (ℝ × Unit)) = univ :=
    image_univ_of_surjective Prod.fst_surjective
  refine ⟨⟨fun _ _ => rfl, ?_, fun _ O hO => .of_forall fun _ _ _ => mem_of_mem_nhds hO,
    fun {_ x _} _ => ?_⟩, fun z _ _ => ⟨hW ▸ trivial, 0, fun _ => 0, by simp,
      hW ▸ isLocalEquation_line z.1, fun _ _ => trivial,
      fun t _ => ⟨t, Subsingleton.elim _ _, rfl⟩⟩⟩
  · rw [hW]
    exact FamilySanity.isContinuousFamily_const_iff.2
      ⟨subset_univ _, subset_univ _, fun x _ => ⟨0, _, by simp, isLocalEquation_line x⟩⟩
  · rw [hW, tangentSpace_eq_ker (isLocalEquation_line x) trivial]
    simp

/-! ### The parabola -/

/-- The parabola `y = x ^ 2` in the plane. -/
def parabola : Set (ℝ × ℝ) := {x | x.2 = x.1 ^ 2}

/-- The derivative of the equation of the parabola. -/
theorem fderiv_parabola (x e : ℝ × ℝ) :
    fderiv ℝ (fun e (_ : Fin 1) => e.2 - e.1 ^ 2) x e = fun _ => e.2 - 2 * x.1 * e.1 := by
  have h : HasFDerivAt (fun e : ℝ × ℝ => fun _ : Fin 1 => e.2 - e.1 ^ 2)
      (ContinuousLinearMap.pi fun _ =>
        ContinuousLinearMap.snd ℝ ℝ ℝ - (2 * x.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
    hasFDerivAt_pi.2 fun _ => by
      simpa using (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).fun_sub
        ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).pow 2)
  rw [h.fderiv]
  simp

/-- The parabola has its equation as a local equation at each point. -/
theorem isLocalEquation_parabola (x : ℝ × ℝ) :
    IsLocalEquation parabola x fun e (_ : Fin 1) => e.2 - e.1 ^ 2 := by
  refine ⟨by fun_prop, fun w => ⟨(0, w 0), ?_⟩, univ, isOpen_univ, trivial, ?_⟩
  · rw [fderiv_parabola]
    funext i
    simp [Subsingleton.elim i 0]
  · ext e
    simp [parabola, funext_iff, sub_eq_zero]

/-- The parabola is closed. -/
theorem isClosed_parabola : IsClosed parabola :=
  isClosed_eq continuous_snd (continuous_fst.pow 2)

/-- The parabola is a curve. -/
theorem isSubmanifold_parabola : IsSubmanifold 1 parabola :=
  fun x _ => ⟨1, _, by simp [Module.finrank_prod], isLocalEquation_parabola x⟩

/-- The height is regular at the points of the parabola other than its lowest point. -/
theorem isSubmersiveOnAt_parabola_iff {x : ℝ × ℝ} (hx : x ∈ parabola) :
    IsSubmersiveOnAt 1 parabola (LinearMap.snd ℝ ℝ ℝ) ⊤ x ↔ x.1 ≠ 0 := by
  have hF := isLocalEquation_parabola x
  have mem (e : ℝ × ℝ) : e ∈ tangentSpace parabola x ↔ e.2 = 2 * x.1 * e.1 := by
    rw [tangentSpace_eq_ker hF hx, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, fderiv_parabola]
    simp [funext_iff, sub_eq_zero]
  rw [isSubmersiveOnAt_iff_map_tangentSpace hx,
    and_iff_right ⟨1, _, by simp [Module.finrank_prod], hF⟩]
  constructor
  · intro h h0
    obtain ⟨e, he, h1⟩ := h.ge (Submodule.mem_top (x := (1 : ℝ)))
    simp [(mem e).1 he, h0] at h1
  · refine fun h => eq_top_iff.2 fun t _ => ⟨(t / (2 * x.1), t), (mem _).2 ?_, rfl⟩
    field_simp

/-- Value. The parabola is regular at the levels in `B` exactly when `B` does not contain the height
of its lowest point. -/
theorem parabola_mem_regularAt_iff {B : Set ℝ} :
    {z | z.1 = z.2} ∈ regularAt 1 univ (fun y : parabola => tangentSpace parabola (y : ℝ × ℝ))
      (LinearMap.snd ℝ ℝ ℝ) B ↔ 0 ∉ B := by
  have hW : Prod.fst '' {z : (ℝ × ℝ) × parabola | z.1 = z.2} = parabola := by
    ext x
    simp
  refine (and_iff_right
    (isStructuredFamily_const isClosed_parabola isSubmanifold_parabola)).trans ?_
  rw [hW]
  constructor
  · intro h h0
    exact (isSubmersiveOnAt_parabola_iff (x := 0) (by simp [parabola])).1
      (h (0, ⟨0, by simp [parabola]⟩) rfl h0) rfl
  · rintro h ⟨x, y⟩ hxy hB
    obtain rfl : x = y := hxy
    refine (isSubmersiveOnAt_parabola_iff y.2).2 fun h0 => h ?_
    have : (y : ℝ × ℝ).2 = 0 := by simpa [h0] using show (y : ℝ × ℝ).2 = (y : ℝ × ℝ).1 ^ 2 from y.2
    exact this ▸ hB

/-- Example. The ordered functions `a i` of the parameter, any two of which agree on an open set,
are the cuts of the constant family of parabolas exactly when they have no zeros. -/
theorem exists_cutFamily_parabola_iff {n : ℕ∞} {p : ℕ} {P : Type} [TopologicalSpace P]
    {a : Fin (p + 1) → P → ℝ} (hc : ∀ i, Continuous (a i)) (hm : Monotone a)
    (ho : ∀ i j, IsOpen {s | a i s = a j s}) :
    (∃ W : CutFamily (⊤ : Subfunctor (structuredFamilies n 1 univ
      fun y : parabola => tangentSpace parabola (y : ℝ × ℝ))) (LinearMap.snd ℝ ℝ ℝ) p P,
        (∀ s, W.member s = {z | z.1 = z.2}) ∧ W.cut = a) ↔
      ∀ i s, a i s ≠ 0 := by
  constructor
  · rintro ⟨W, hW, rfl⟩ i s h0
    have h := W.mem_regularAt s
    rw [hW s] at h
    exact parabola_mem_regularAt_iff.1 h ⟨i, h0⟩
  · intro h
    exact ⟨{
      member := fun _ => {z | z.1 = z.2}
      isStructuredFamily := isStructuredFamily_const isClosed_parabola isSubmanifold_parabola
      mem := trivial
      cut := a
      continuous_cut := hc
      monotone_cut := hm
      isOpen_cut_eq := ho
      mem_regularAt := fun s => parabola_mem_regularAt_iff.2 (by
        rintro ⟨i, hi⟩
        exact h i s hi) }, fun _ => rfl, rfl⟩

end Published2.ManifoldSpace.CutsSanity
