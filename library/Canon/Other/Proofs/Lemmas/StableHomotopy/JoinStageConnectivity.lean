import Canon.Other.Proofs.Lemmas.StableHomotopy.JoinStageGlue
import Canon.Other.Proofs.Lemmas.StableHomotopy.SuspensionMayerVietoris
import Canon.Other.Proofs.Lemmas.StableHomotopy.SuspensionPlus

/-!
# The stable connectivity of the stages of the join

The join of `L + 1` copies of a compact space, times a compact space `P`, with a point added is
the double mapping cylinder of the projections of `(J × K × P)₊`, `J` the join one stage lower, to
`(J × P)₊` and `(K × P)₊`. The second projection has a section, so by induction on `L` the
projection to `P₊` has no kernel on stable homotopy below degree `L`.

## Main results

* `Canon.StableHomotopy.JoinStage.eq_zero_of_plusHom_snd_eq_zero`
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval
open CategoryTheory Spectrum

/-- A based bijection from a compact space to a Hausdorff space is a stable equivalence. -/
theorem stableEquivalences_suspensionMap_of_bijective {Z Z' : TopCat.{0}} {z₀ : Z} {z₀' : Z'}
    [CompactSpace Z] [T2Space Z'] (f : C(Z, Z')) (hf : f z₀ = z₀') (hb : Function.Bijective f) :
    stableEquivalences (suspensionMap f hf) := by
  let e : Z ≃ₜ Z' := f.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb)
  refine stableEquivalences_suspensionMap f (e.symm : C(Z', Z)) hf
    ((congrArg e.symm hf.symm).trans (e.symm_apply_apply z₀)) ?_ ?_
  · rw [show (e.symm : C(Z', Z)).comp f = ContinuousMap.id Z from
      ContinuousMap.ext e.symm_apply_apply]
    exact ContinuousMap.HomotopicRel.refl _
  · rw [show f.comp (e.symm : C(Z', Z)) = ContinuousMap.id Z' from
      ContinuousMap.ext e.apply_symm_apply]
    exact ContinuousMap.HomotopicRel.refl _

section

variable {B C D : Type} [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]

/-- The map on stable homotopy of a map, the base points added. -/
abbrev plusHom (f : C(B, C)) (k : ℤ) :
    (suspensionSpectrum (plusSpace B) (plusBase B)).StableHomotopyGroup k →+
      (suspensionSpectrum (plusSpace C) (plusBase C)).StableHomotopyGroup k :=
  stableHomotopyHom (suspensionMap (plusMap f) (plusMap_base f)) k

theorem plusHom_plusHom (g : C(C, D)) (f : C(B, C)) (k : ℤ)
    (c : (suspensionSpectrum (plusSpace B) (plusBase B)).StableHomotopyGroup k) :
    plusHom g k (plusHom f k c) = plusHom (g.comp f) k c := by
  refine (stableHomotopyMap_suspensionMap_comp (Z' := plusSpace C) (Z'' := plusSpace D)
    (plusMap f) (plusMap_base f) (plusMap g) (plusMap_base g) k c).trans ?_
  show stableHomotopyMap _ k c = stableHomotopyMap _ k c
  congr 2
  exact plusMap_comp g f

theorem plusHom_id (k : ℤ)
    (c : (suspensionSpectrum (plusSpace B) (plusBase B)).StableHomotopyGroup k) :
    plusHom (ContinuousMap.id B) k c = c := by
  have e : suspensionMap (plusMap (ContinuousMap.id B)) (plusMap_base (ContinuousMap.id B)) =
      𝟙 (suspensionSpectrum (plusSpace B) (plusBase B)) := by
    refine Eq.trans ?_ suspensionMap_id
    congr 1
    exact plusMap_id
  show stableHomotopyMap _ k c = c
  rw [e, stableHomotopyMap_id]
  rfl

end

namespace JoinStage

variable (K : Type) [TopologicalSpace K] (L : ℕ) (P : Type) [TopologicalSpace P]

/-- The first projection of the lines. -/
def dropLast : C(JoinStage K L × K × P, JoinStage K L × P) :=
  ⟨fun p => (p.1, p.2.2), continuous_fst.prodMk (continuous_snd.comp continuous_snd)⟩

variable [One K]

/-- The lines as a map from the double mapping cylinder. -/
def lineMap : C(doubleCylinderSpace (plusMap (dropLast K L P))
      (plusMap (ContinuousMap.snd : C(JoinStage K L × K × P, K × P)))
      (plusBase (JoinStage K L × K × P)) (plusBase (JoinStage K L × P)),
    plusSpace (JoinStage K (L + 1) × P)) :=
  DoubleCylinder.desc
    (plusMap ⟨fun p : JoinStage K L × P => (joinLast p.1 1 0, p.2),
      (continuous_joinLast.comp ((continuous_fst.prodMk continuous_const).prodMk
        continuous_const)).prodMk continuous_snd⟩)
    (plusMap ⟨fun p : K × P => (joinLast point p.1 1, p.2),
      (continuous_joinLast.comp ((continuous_const.prodMk continuous_fst).prodMk
        continuous_const)).prodMk continuous_snd⟩)
    ⟨fun q => Sum.map (fun r => (joinLast r.1.1 r.1.2.1 r.2, r.1.2.2)) id
        (Sum.map id Prod.fst (Homeomorph.sumProdDistrib q)),
      ((((continuous_joinLast.comp (((continuous_fst.comp continuous_fst).prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd))).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_fst))).sumMap continuous_id).comp
        ((continuous_id.sumMap continuous_fst).comp (Homeomorph.continuous _))⟩
    (by
      rintro (⟨x, k, p⟩ | ⟨⟩)
      · exact congrArg Sum.inl (Prod.ext (joinLast_zero_eq x k 1) rfl)
      · rfl)
    (by
      rintro (⟨x, k, p⟩ | ⟨⟩)
      · exact congrArg Sum.inl (Prod.ext (joinLast_one_eq x point k) rfl)
      · rfl)
    (fun _ => rfl)

variable {K L P}

theorem lineMap_ofLine (x : JoinStage K L) (k : K) (p : P) (τ : I) :
    lineMap K L P (DoubleCylinder.ofLine _ _ _ _ (Sum.inl (x, k, p), τ)) =
      Sum.inl (joinLast x k τ, p) :=
  rfl

theorem bijective_lineMap : Function.Bijective (lineMap K L P) := by
  refine ⟨fun c c' h => ?_, fun y => ?_⟩
  · have canon : ∀ d : doubleCylinderSpace (plusMap (dropLast K L P))
        (plusMap (ContinuousMap.snd : C(JoinStage K L × K × P, K × P)))
        (plusBase (JoinStage K L × K × P)) (plusBase (JoinStage K L × P)),
        ∃ a τ, DoubleCylinder.ofLine _ _ _ _ (a, τ) = d := by
      refine DoubleCylinder.induction (fun a τ => ⟨a, τ, rfl⟩) ?_ ?_
      · rintro (⟨x, p⟩ | ⟨⟩)
        · exact ⟨Sum.inl (x, 1, p), 0, DoubleCylinder.ofLine_zero _⟩
        · exact ⟨plusBase _, 0, DoubleCylinder.ofLine_zero _⟩
      · rintro (⟨k, p⟩ | ⟨⟩)
        · exact ⟨Sum.inl (point, k, p), 1, DoubleCylinder.ofLine_one _⟩
        · exact ⟨plusBase _, 1, DoubleCylinder.ofLine_one _⟩
    obtain ⟨a, τ, rfl⟩ := canon c
    obtain ⟨a', τ', rfl⟩ := canon c'
    rcases a with ⟨x, k, p⟩ | ⟨⟩ <;> rcases a' with ⟨x', k', p'⟩ | ⟨⟩
    · have h' : (joinLast x k τ, p) = (joinLast x' k' τ', p') := Sum.inl_injective h
      obtain ⟨hj, rfl⟩ := Prod.mk.inj h'
      obtain ⟨rfl, hk, hx⟩ := eq_of_joinLast_eq hj
      by_cases h0 : τ = 0
      · subst h0
        obtain rfl := hx zero_ne_one
        exact (DoubleCylinder.ofLine_zero _).trans
          (DoubleCylinder.ofLine_zero (f := plusMap (dropLast K L P)) (Sum.inl (x, k', p))).symm
      · obtain rfl := hk h0
        by_cases h1 : τ = 1
        · subst h1
          exact (DoubleCylinder.ofLine_one _).trans (DoubleCylinder.ofLine_one
            (g := plusMap (ContinuousMap.snd : C(JoinStage K L × K × P, K × P)))
            (Sum.inl (x', k, p))).symm
        · rw [hx h1]
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · exact (DoubleCylinder.ofLine_base τ).trans (DoubleCylinder.ofLine_base τ').symm
  · rcases y with ⟨y, p⟩ | ⟨⟩
    · obtain ⟨x, k, τ, rfl⟩ := exists_joinLast_eq y
      exact ⟨_, lineMap_ofLine x k p τ⟩
    · exact ⟨DoubleCylinder.base _ _ _ _, rfl⟩

/-- The projection of a stage times `P` to `P`, points added, has no kernel on stable homotopy
below the stage. -/
theorem eq_zero_of_plusHom_snd_eq_zero {K : Type} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [One K] (L : ℕ) : ∀ (P : Type) [TopologicalSpace P] [CompactSpace P] [T2Space P]
      (k : ℤ), k < L → ∀ c : (suspensionSpectrum (plusSpace (JoinStage K L × P))
        (plusBase (JoinStage K L × P))).StableHomotopyGroup k,
      plusHom ContinuousMap.snd k c = 0 → c = 0 := by
  induction L with
  | zero => exact fun P _ _ _ k hk c _ => (subsingleton_plusSpace_of_neg _ hk).elim c 0
  | succ L ih =>
    intro P _ _ _ k hk c hc
    let f := plusMap (dropLast K L P)
    let g := plusMap (ContinuousMap.snd : C(JoinStage K L × K × P, K × P))
    have hf : f (plusBase _) = plusBase (JoinStage K L × P) := plusMap_base _
    have hg : g (plusBase _) = plusBase (K × P) := plusMap_base _
    have hΘ : lineMap K L P (DoubleCylinder.base f g (plusBase _) (plusBase _)) = plusBase _ := rfl
    have hbij := stableEquivalences_suspensionMap_of_bijective (lineMap K L P) hΘ
      bijective_lineMap k
    obtain ⟨c, rfl⟩ := hbij.2 c
    have hd : cylinderBoundary f (plusBase _) hg k c = 0 :=
      ih (K × P) _ (by push_cast at hk ⊢; omega) _ (suspensionMap_cylinderBoundary hg k c)
    obtain ⟨x, y, rfl⟩ := (cylinderBoundary_eq_zero_iff hf hg k c).1 hd
    -- the second map has a section, so the class comes from the first space
    let s : C(K × P, JoinStage K L × K × P) :=
      ⟨fun q => (point, q), continuous_const.prodMk continuous_id⟩
    have hy : stableHomotopyMap (cylinderRight f (plusBase _) hg) k y =
        stableHomotopyMap (cylinderLeft f g (plusBase _) (plusBase _)) k
          (plusHom (dropLast K L P) k (plusHom s k y)) := by
      refine Eq.trans ?_ (cylinderLeft_map_eq_cylinderRight_map hf hg k (plusHom s k y)).symm
      refine congrArg _ ?_
      refine Eq.trans ?_ (plusHom_plusHom ContinuousMap.snd s k y).symm
      rw [show (ContinuousMap.snd : C(JoinStage K L × K × P, K × P)).comp s =
        ContinuousMap.id _ from ContinuousMap.ext fun _ => rfl]
      exact (plusHom_id k y).symm
    obtain ⟨x, hx⟩ : ∃ x', stableHomotopyMap (cylinderLeft f g (plusBase _) (plusBase _)) k x' =
        stableHomotopyMap (cylinderLeft f g (plusBase _) (plusBase _)) k x +
          stableHomotopyMap (cylinderRight f (plusBase _) hg) k y :=
      ⟨x + plusHom (dropLast K L P) k (plusHom s k y), by
        rw [hy]; exact map_add (stableHomotopyHom _ k) _ _⟩
    rw [← hx] at hc ⊢
    let i : C(JoinStage K L × P, JoinStage K (L + 1) × P) :=
      ⟨fun p => (joinLast p.1 1 0, p.2), (continuous_joinLast.comp
        ((continuous_fst.prodMk continuous_const).prodMk continuous_const)).prodMk continuous_snd⟩
    have hi : stableHomotopyMap (suspensionMap (lineMap K L P) hΘ) k
        (stableHomotopyMap (cylinderLeft f g (plusBase _) (plusBase _)) k x) = plusHom i k x :=
      stableHomotopyMap_suspensionMap_comp (Z' := doubleCylinderSpace f g _ _)
        (Z'' := plusSpace (JoinStage K (L + 1) × P)) _ rfl (lineMap K L P) hΘ k x
    rw [hi, plusHom_plusHom, show (ContinuousMap.snd : C(JoinStage K (L + 1) × P, P)).comp i =
      ContinuousMap.snd from ContinuousMap.ext fun _ => rfl] at hc
    -- the first inclusion factors through the second, up to homotopy along the lines
    let t : C(JoinStage K L × P, JoinStage K L × K × P) :=
      ⟨fun p => (p.1, 1, p.2), continuous_fst.prodMk (continuous_const.prodMk continuous_snd)⟩
    have h0 : stableHomotopyMap (cylinderLeft f g (plusBase _) (plusBase _)) k x = 0 := by
      have e : x = plusHom (dropLast K L P) k (plusHom t k x) := by
        refine Eq.trans ?_ (plusHom_plusHom (dropLast K L P) t k x).symm
        rw [show (dropLast K L P).comp t = ContinuousMap.id _ from ContinuousMap.ext fun _ => rfl]
        exact (plusHom_id k x).symm
      rw [e]
      refine (cylinderLeft_map_eq_cylinderRight_map hf hg k (plusHom t k x)).trans ?_
      have e' : plusHom ContinuousMap.snd k (plusHom t k x) = 0 := by
        rw [plusHom_plusHom, show (ContinuousMap.snd : C(JoinStage K L × K × P, K × P)).comp t =
          (⟨fun p => (1, p), continuous_const.prodMk continuous_id⟩ : C(P, K × P)).comp
            ContinuousMap.snd from ContinuousMap.ext fun _ => rfl, ← plusHom_plusHom, hc, map_zero]
      exact (congrArg _ e').trans (stableHomotopyMap_zero _ k)
    rw [h0]
    exact stableHomotopyMap_zero _ k

end JoinStage

end StableHomotopy

end Canon

end
