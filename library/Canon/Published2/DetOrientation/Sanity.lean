/-
Tests for orientations of the determinant lines of a family of linear operators.
-/
import Canon.InstantonFloer.Framing.Sanity
import Canon.Lemmas.Links2.DetOrientation.Multiplication
import Canon.Lemmas.Links2.DetOrientation.Realised
import Canon.Published2.DetOrientation
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# Tests for orientations of the determinant lines of a family

A norm continuous family of bounded operators of Banach spaces is a continuous family of Fredholm
operators exactly when each of them is Fredholm.  The identity of the line and its negative, joined
by a jump, are no continuous family, and neither is a translation, which is not linear.

A framing that all operators of a family have in common orients the determinant lines of the family.
On a path connected space this orientation and its opposite are the only two.  For the
multiplications `u ↦ a u` of the line, with `a` in the line, an orientation changes sign at `a = 0`.
-/

namespace Published2.DetOrientation.Sanity

open Set SingularInstanton SingularInstanton.FramingSanity FloerAnalysis.Orientation Topology
open ContinuousLinearMap (IsFredholm)

section Banach

variable {P W E : Type*} [TopologicalSpace P] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [CompleteSpace W] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Bounded operators.**  A norm continuous family of bounded operators of Banach spaces is a
continuous family of Fredholm operators exactly when each of them is Fredholm. -/
theorem isFredholmFamily_iff {L : P → W →L[ℝ] E} (hc : Continuous L) :
    IsFredholmFamily (fun p => L p) univ univ (range fun ℓ : W →L[ℝ] ℝ => (ℓ : W → ℝ)) ↔
      ∀ p, IsFredholm (L p) := by
  refine ⟨fun h p => ?_, fun h => ?_⟩
  · obtain ⟨V, hV, g, hg, -⟩ := h.exists_framing p
    exact isFredholm_of_isFraming (hg p (mem_of_mem_nhds hV))
  · let R : Realisation (⊤ : Submodule ℝ W) (⊤ : Submodule ℝ E)
        (range fun ℓ : W →L[ℝ] ℝ => (ℓ : W → ℝ)) W E :=
      { emb := Submodule.subtype ⊤
        tgt := Submodule.subtype ⊤
        emb_injective := Subtype.val_injective
        tgt_injective := Subtype.val_injective
        denseRange_tgt := Function.Surjective.denseRange fun x => ⟨⟨x, trivial⟩, rfl⟩
        exists_form := by rintro - ⟨ℓ, rfl⟩; exact ⟨ℓ, fun _ => rfl⟩
        forms_separate := fun u hu => Subtype.ext <|
          SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun ℓ => hu _ ⟨ℓ, rfl⟩ }
    exact isFredholmFamily_of_realises R (L := L) (fun p =>
      ⟨⟨fun u v => (L p).map_add u v, fun c u => (L p).map_smul c u⟩, fun _ => trivial,
        fun _ => rfl, fun w _ _ => ⟨⟨w, trivial⟩, rfl⟩⟩) h hc

/-- **The zero operator** of an infinite dimensional space is not Fredholm. -/
theorem not_isFredholmFamily_zero [Nonempty P] (h : ¬ FiniteDimensional ℝ W) :
    ¬ IsFredholmFamily (fun (_ : P) (_ : W) => (0 : E)) univ univ
      (range fun ℓ : W →L[ℝ] ℝ => (ℓ : W → ℝ)) := fun hF => h <| by
  have h1 := ((isFredholmFamily_iff (P := P) (L := fun _ => (0 : W →L[ℝ] E))
    continuous_const).1 hF (Classical.arbitrary P)).finite_ker
  exact Module.Finite.of_surjective (0 : W →L[ℝ] E).ker.subtype fun w => ⟨⟨w, rfl⟩, rfl⟩

end Banach

/-- **A translation** of the line is bijective but not linear. -/
theorem not_isFredholmFamily_translation :
    ¬ IsFredholmFamily (fun (_ : Unit) (u : ℝ) => u + 1) univ univ {q | IsLinearMap ℝ q} :=
  fun h => by
  obtain ⟨⟨E, hE, hl⟩, -⟩ := h.isLinearOn ()
  simpa using hl.map_zero

/-- **The multiplications of the line** are a continuous family of Fredholm operators. -/
theorem isFredholmFamily_mul :
    IsFredholmFamily (fun a u : ℝ => a * u) univ univ {q | IsLinearMap ℝ q} :=
  ⟨isLinearOn_mul, fun _ => ⟨univ, Filter.univ_mem, graphFraming,
    fun a _ => isFraming_graphFraming a, fun f _ => continuousOn_solve_graphFraming univ f⟩⟩

/-- **A jump.**  The identity of the line and its negative, joined by a jump, are no continuous
family. -/
theorem not_isFredholmFamily_jump :
    ¬ IsFredholmFamily (fun a u : ℝ => (if a < 0 then -1 else 1) * u) univ univ
      {q | IsLinearMap ℝ q} := fun h => by
  obtain ⟨V, hV, g, hg, hc⟩ := h.exists_framing 0
  obtain ⟨h2, h1⟩ := hc 1 trivial (g.Q 1)
  specialize h1 (fun u => u) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  set D : ℝ → ℝ → ℝ := fun a u => (if a < 0 then -1 else 1) * u
  have hl : ∀ᶠ a in 𝓝[<] (0 : ℝ), a ∈ V ∧ a < 0 :=
    Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds hV) self_mem_nhdsWithin
  obtain ⟨a, haV, ha⟩ := hl.exists
  have hs : ∀ᶠ b in 𝓝[<] (0 : ℝ), Border.solve (D a) univ g.ψ g.Q g.M (1, g.Q 1) =
      Border.solve (D b) univ g.ψ g.Q g.M (1, g.Q 1) := hl.mono fun b hb => by
    simp only [D, hb.2, ha]
  have h0 : Border.solve (D 0) univ g.ψ g.Q g.M (1, g.Q 1) = (1, 0) :=
    Border.solve_eq ((hg 0 (mem_of_mem_nhds hV)).2.2.2.2 1 trivial _)
      ⟨trivial, by simp [Border.extend]⟩
  -- the solution for negative parameters is the one at zero
  have h3 : Border.solve (D a) univ g.ψ g.Q g.M (1, g.Q 1) = (1, 0) := h0 ▸ Prod.ext
    (tendsto_nhds_unique (tendsto_const_nhds.congr' (hs.mono fun _ => congrArg Prod.fst))
      ((h1.continuousAt hV).mono_left nhdsWithin_le_nhds))
    (tendsto_nhds_unique (tendsto_const_nhds.congr' (hs.mono fun _ => congrArg Prod.snd))
      ((h2.continuousAt hV).mono_left nhdsWithin_le_nhds))
  have h4 := (Border.solve_spec ((hg a haV).2.2.2.2 1 trivial (g.Q 1)).exists).2
  have h5 : D a 1 + ∑ j, (0 : ℝ) * g.ψ j = 1 := congrArg Prod.fst (h3 ▸ h4 :)
  norm_num [D, ha] at h5

section Linear

universe u v

variable {P : Type*} [TopologicalSpace P] {U : Type u} {T : Type v} [AddCommGroup U] [Module ℝ U]
  [AddCommGroup T] [Module ℝ T] {D : P → U → T} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T}
  {Q0 : Set (U → ℝ)} {o o' : P → Border U T → ℤ} {g : Border U T}

/-- The inverse of the extended operators depends continuously on the parameter. -/
def IsContinuousInverse (D : P → U → T) (U0 : Set U) (T0 : Set T) (Q0 : Set (U → ℝ))
    (g : Border U T) : Prop :=
  ∀ f ∈ T0, ∀ y : Fin g.n → ℝ,
    Continuous (fun p => (Border.solve (D p) U0 g.ψ g.Q g.M (f, y)).2) ∧
      ∀ q ∈ Q0, Continuous fun p => q (Border.solve (D p) U0 g.ψ g.Q g.M (f, y)).1

/-- **A common framing** with continuous inverses makes a continuous family. -/
theorem isFredholmFamily_of_framing (hD : ∀ p, IsLinearMap ℝ fun u : U0 => D p u)
    (hg : ∀ p, g.IsFraming (D p) U0 T0 Q0) (hc : IsContinuousInverse D U0 T0 Q0 g) :
    IsFredholmFamily D U0 T0 Q0 :=
  ⟨fun p => IsLinearOn.of_isLinearMap (hD p), fun _ => ⟨univ, Filter.univ_mem, g, fun p _ => hg p,
    fun f hf y => ⟨(hc f hf y).1.continuousOn, fun q hq => ((hc f hf y).2 q hq).continuousOn⟩⟩⟩

/-- Transport along a path all of whose operators have the framing `g`. -/
theorem transportSign_path (hD : ∀ p, IsLinearMap ℝ fun u : U0 => D p u)
    (hg : ∀ p, g.IsFraming (D p) U0 T0 Q0) (hc : IsContinuousInverse D U0 T0 Q0 g) {p q : P}
    (γ : Path p q) (b b' : Border U T) :
    TransportSign (fun t => D (γ.extend t)) (U0 : Set U) T0 Q0 b b'
      (relSign (D p) (U0 : Set U) T0 Q0 b g * relSign (D q) (U0 : Set U) T0 Q0 g b') :=
  ⟨fun t _ => IsLinearOn.of_isLinearMap (hD _), 0, ![0, 1], fun _ => g, rfl, rfl,
    Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; simp, fun _ t _ => hg _,
    fun _ f hf y => ⟨((hc f hf y).1.comp γ.continuous_extend).continuousOn, fun q hq =>
      (((hc f hf y).2 q hq).comp γ.continuous_extend).continuousOn⟩, by simp⟩

variable [LocallyPathConnectedSpace P]

/-- **A common framing** of all operators of a family orients its determinant lines. -/
theorem isOrientation_relSign (hD : ∀ p, IsLinearMap ℝ fun u : U0 => D p u)
    (hg : ∀ p, g.IsFraming (D p) U0 T0 Q0) (hc : IsContinuousInverse D U0 T0 Q0 g) :
    IsOrientation D U0 T0 Q0 fun p b => relSign (D p) (U0 : Set U) T0 Q0 b g where
  toIsFredholmFamily := isFredholmFamily_of_framing hD hg hc
  eq_one_or p b hb := Int.isUnit_iff.1 (isUnit_relSign (hD p) hb (hg p))
  transport p q γ b b' σ hb hb' h := by
    rw [h.eq_sign (transportSign_path hD hg hc γ b b'), relSign_comm (hD q), mul_right_comm,
      Int.isUnit_mul_self (isUnit_relSign (hD p) hb (hg p)), one_mul]

/-- **Two framings of one operator** have signs that differ by their relative sign. -/
theorem relSign_mul_eq (ho : IsOrientation D U0 T0 Q0 o) (p : P)
    (hD : IsLinearMap ℝ fun u : U0 => D p u) {b b' : Border U T}
    (hb : b.IsFraming (D p) U0 T0 Q0) (hb' : b'.IsFraming (D p) U0 T0 Q0) :
    o p b' = relSign (D p) (U0 : Set U) T0 Q0 b b' * o p b :=
  ho.transport p p (Path.refl p) b b' _ hb hb' <| by
    simpa using transportSign_const (D := D p) hD hb (g := b')

/-- **The opposite orientation.** -/
theorem isOrientation_neg (ho : IsOrientation D U0 T0 Q0 o) :
    IsOrientation D U0 T0 Q0 fun p b => -o p b where
  toIsFredholmFamily := ho.toIsFredholmFamily
  eq_one_or p b hb := (ho.eq_one_or p b hb).symm.imp (fun h => by simp [h]) fun h => by simp [h]
  transport p q γ b b' σ hb hb' h := by
    rw [ho.transport p q γ b b' σ hb hb' h, mul_neg]

/-- **Two orientations.**  On a path connected space with a common framing of all operators any two
orientations are equal or opposite. -/
theorem eq_or_eq_neg [PathConnectedSpace P] (hD : ∀ p, IsLinearMap ℝ fun u : U0 => D p u)
    (hg : ∀ p, g.IsFraming (D p) U0 T0 Q0) (hc : IsContinuousInverse D U0 T0 Q0 g)
    (ho : IsOrientation D U0 T0 Q0 o) (ho' : IsOrientation D U0 T0 Q0 o') :
    (∀ p b, b.IsFraming (D p) U0 T0 Q0 → o' p b = o p b) ∨
      ∀ p b, b.IsFraming (D p) U0 T0 Q0 → o' p b = -o p b := by
  obtain ⟨p0⟩ := ‹PathConnectedSpace P›.nonempty
  have key : ∀ o : P → Border U T → ℤ, IsOrientation D U0 T0 Q0 o → ∀ p b,
      b.IsFraming (D p) U0 T0 Q0 → o p b = relSign (D p0) (U0 : Set U) T0 Q0 g g *
        relSign (D p) (U0 : Set U) T0 Q0 g b * o p0 g := fun o ho p b hb =>
    ho.transport p0 p (PathConnectedSpace.somePath p0 p) g b _ (hg p0) hb
      (transportSign_path hD hg hc _ g b)
  have h : o' p0 g = o p0 g ∨ o' p0 g = -o p0 g := by
    rcases ho.eq_one_or p0 g (hg p0) with h | h <;>
      rcases ho'.eq_one_or p0 g (hg p0) with h' | h' <;> simp [h, h']
  refine h.imp (fun h p b hb => ?_) fun h p b hb => ?_
  · rw [key o' ho' p b hb, key o ho p b hb, h]
  · rw [key o' ho' p b hb, key o ho p b hb, h, mul_neg]

end Linear

/-- The forms in the tests of the library are the linear ones. -/
theorem lineForms_eq : lineForms = {q | IsLinearMap ℝ q} :=
  Set.ext fun q => ⟨fun ⟨c, hq⟩ => hq ▸ ⟨fun u v => mul_add c u v, fun r u => mul_left_comm c r u⟩,
    fun h => ⟨q 1, funext fun u => by simpa [mul_comm] using h.map_smul u 1⟩⟩

/-- The second border of the library frames all multiplications, with continuous inverses. -/
theorem isContinuousInverse_graphBorder :
    IsContinuousInverse scale univ univ lineForms graphBorder := fun f _ y => by
  have h := continuousOn_solve_graphFraming univ f y
  rw [← lineForms_eq] at h
  exact ⟨continuousOn_univ.1 h.1, fun q hq => continuousOn_univ.1 (h.2 q hq)⟩

/-- **The multiplications of the line** have an orientation. -/
theorem exists_isOrientation_mul :
    ∃ o, IsOrientation (fun a u : ℝ => a * u) univ univ {q | IsLinearMap ℝ q} o :=
  ⟨_, lineForms_eq ▸ isOrientation_relSign (U0 := ⊤) (T0 := ⊤) isLinearMap_scale
    isFraming_graphBorder isContinuousInverse_graphBorder⟩

/-- **Crossing zero.**  An orientation of the multiplications gives the empty framing one sign for
positive factors and the other for negative ones. -/
theorem orientation_emptyBorder {o : ℝ → Border ℝ ℝ → ℤ}
    (ho : IsOrientation scale univ univ lineForms o) {a b : ℝ} (ha : 0 < a) (hb : b < 0) :
    o b emptyBorder = -o a emptyBorder := by
  have h := ho.transport a b (PathConnectedSpace.somePath a b) emptyBorder emptyBorder _
    (isFraming_emptyBorder ha.ne') (isFraming_emptyBorder hb.ne)
    (transportSign_path (U0 := ⊤) (T0 := ⊤) isLinearMap_scale isFraming_graphBorder
      isContinuousInverse_graphBorder _ _ _)
  rw [h]
  show relSign (scale a) univ univ lineForms emptyBorder graphBorder *
    relSign (scale b) univ univ lineForms graphBorder emptyBorder * _ = _
  rw [relSign_emptyBorder_graphBorder ha.ne', relSign_graphBorder_emptyBorder hb.ne, sign_pos ha,
    sign_neg hb]
  simp

/-- The signs of a common framing, reversed for negative factors, are no orientation: they jump. -/
theorem not_isOrientation_jump :
    ¬ IsOrientation (fun a u : ℝ => a * u) univ univ {q | IsLinearMap ℝ q} fun a b =>
      (if a < 0 then -1 else 1) * relSign (fun u => a * u) univ univ {q | IsLinearMap ℝ q} b
        ⟨1, 1, fun _ => 1, fun u _ => u, 0⟩ := fun h => by
  rw [← lineForms_eq] at h
  have h1 := orientation_emptyBorder h one_pos neg_one_lt_zero
  have e1 : relSign (fun u : ℝ => 1 * u) univ univ lineForms emptyBorder
    ⟨1, 1, fun _ => 1, fun u _ => u, 0⟩ = _ := relSign_emptyBorder_graphBorder one_ne_zero
  have e2 : relSign (fun u : ℝ => -1 * u) univ univ lineForms emptyBorder
    ⟨1, 1, fun _ => 1, fun u _ => u, 0⟩ = _ := relSign_emptyBorder_graphBorder (by norm_num)
  beta_reduce at h1
  rw [e1, e2] at h1
  norm_num [sign_neg] at h1

/-- The same sign for all framings is no orientation. -/
theorem not_isOrientation_one :
    ¬ IsOrientation (fun a u : ℝ => a * u) univ univ {q | IsLinearMap ℝ q} fun _ _ => 1 :=
  fun h => by
  have h1 := orientation_emptyBorder (lineForms_eq ▸ h) one_pos neg_one_lt_zero
  norm_num at h1

/-- The sign zero is no orientation. -/
theorem not_isOrientation_zero :
    ¬ IsOrientation (fun a u : ℝ => a * u) univ univ {q | IsLinearMap ℝ q} fun _ _ => 0 :=
  fun h => by
  have h1 := (lineForms_eq ▸ h : IsOrientation scale univ univ lineForms fun _ _ => 0).eq_one_or 1
    graphBorder (isFraming_graphBorder 1)
  norm_num at h1

/-- A translation has no determinant line to orient. -/
theorem not_isOrientation_translation :
    ¬ IsOrientation (fun (_ : Unit) (u : ℝ) => u + 1) univ univ {q | IsLinearMap ℝ q}
      fun _ _ => 1 :=
  fun h => not_isFredholmFamily_translation h.toIsFredholmFamily

end Published2.DetOrientation.Sanity
