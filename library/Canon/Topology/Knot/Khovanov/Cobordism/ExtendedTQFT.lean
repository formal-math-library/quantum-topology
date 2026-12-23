import Canon.Topology.Knot.Khovanov.Cobordism.Corners
import Canon.Skein.Surfaces
import Canon.CategoryTheory.Bicategory.Basic
import Canon.CategoryTheory.Bicategory.TwoCategory.Basic
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Finprod

namespace OneCobordism

variable {L M N : OrientedZeroManifold}

def closing (c c' : OneCobordism M N) : Equiv.Perm (Tail M N) :=
  c.arc.trans c'.arc.symm

abbrev BoundaryCircle (c c' : OneCobordism M N) : Type :=
  Fin c.circles ⊕ Fin c'.circles ⊕ Quotient (Equiv.Perm.SameCycle.setoid (c.closing c'))

def glueStep (c : OneCobordism L M) (d : OneCobordism M N) :
    Tail L M ⊕ Tail M N → (Tail L M ⊕ Tail M N) ⊕ Head L N
  | .inl t => (c.arc t).elim (fun x => .inr (.inl x)) (fun x => .inl (.inr (.inl x)))
  | .inr t => (d.arc t).elim (fun y => .inl (.inl (.inr y))) (fun y => .inr (.inr y))

def IsComposite (c : OneCobordism L M) (d : OneCobordism M N) (e : OneCobordism L N) : Prop :=
  let next := fun s s' => glueStep c d s = .inl s'
  (∀ t h, e.arc t = h ↔ ∃ s,
    Relation.ReflTransGen next (t.elim (.inl ∘ .inl) (.inr ∘ .inr)) s ∧ glueStep c d s = .inr h) ∧
  e.circles = c.circles + d.circles +
    Nat.card (Quot fun s s' : {s // Relation.TransGen next s s} => next s s')

end OneCobordism

variable {M N : OrientedZeroManifold}

structure TwoCobordism (c c' : OneCobordism M N) where
  Comp : Type
  [finite : Finite Comp]
  genus : Comp → ℕ
  comp : c.BoundaryCircle c' → Comp

attribute [instance] TwoCobordism.finite

namespace TwoCobordism

variable {c c' c'' : OneCobordism M N}

def Isomorphic (S T : TwoCobordism c c') : Prop :=
  ∃ e : S.Comp ≃ T.Comp, (∀ k, T.genus (e k) = S.genus k) ∧ ∀ b, T.comp b = e (S.comp b)

def _root_.TwoCobordismClass (c c' : OneCobordism M N) : Type 1 :=
  Quot (@Isomorphic M N c c')

def cylinder (c : OneCobordism M N) : TwoCobordism c c where
  Comp := Fin c.circles ⊕ Quotient (Equiv.Perm.SameCycle.setoid (c.closing c))
  genus _ := 0
  comp := Sum.elim Sum.inl (Sum.elim Sum.inl Sum.inr)

noncomputable def euler (S : TwoCobordism c c') (k : S.Comp) : ℤ :=
  2 - 2 * S.genus k - Nat.card {b // S.comp b = k}

open Classical in
def IsVerticalGluing (S : TwoCobordism c c') (T : TwoCobordism c' c'')
    (U : TwoCobordism c c'') : Prop :=
  ∃ f : S.Comp ⊕ T.Comp → U.Comp, Function.Surjective f ∧
    (∀ x y, f x = f y ↔ Relation.EqvGen (fun x y =>
      ∃ p : OneCobordism.Tail M N ⊕ Fin c'.circles,
        x = .inl (S.comp (p.elim (fun t => .inr (.inr (Quotient.mk _ t))) (fun j => .inr (.inl j))))
        ∧ y = .inr (T.comp (p.elim (fun t => .inr (.inr (Quotient.mk _ t))) .inl))) x y) ∧
    (∀ j, U.comp (.inl j) = f (.inl (S.comp (.inl j)))) ∧
    (∀ j, U.comp (.inr (.inl j)) = f (.inr (T.comp (.inr (.inl j))))) ∧
    (∀ t, U.comp (.inr (.inr (Quotient.mk _ t))) =
      f (.inl (S.comp (.inr (.inr (Quotient.mk _ t)))))) ∧
    ∀ K, U.euler K = (∑ᶠ x, if f x = K then Sum.elim S.euler T.euler x else 0) -
      Nat.card {t // f (.inl (S.comp (.inr (.inr (Quotient.mk _ t))))) = K}

noncomputable def holeCentre (c c' : OneCobordism M N) (b : c.BoundaryCircle c') : ℝ :=
  (Finite.equivFin (c.BoundaryCircle c') b : ℕ) / (Nat.card (c.BoundaryCircle c') + 1) - 1 / 2

noncomputable def holeRadius (c c' : OneCobordism M N) : ℝ :=
  1 / (4 * (Nat.card (c.BoundaryCircle c') + 1))

abbrev space (S : TwoCobordism c c') : Type :=
  Σ k : S.Comp, {x : Canon.Skein.ClosedSurface (S.genus k) // ∀ b, S.comp b = k →
    ∀ z : Canon.Skein.Disc, ‖(z : ℂ) - holeCentre c c' b‖ < holeRadius c c' →
      (Quotient.mk _ z : Canon.Skein.ClosedSurface (S.genus k)) ≠ x}

noncomputable def boundary (S : TwoCobordism c c') : c.BoundaryCircle c' × Circle → S.space :=
  have hr : 0 < holeRadius c c' := by
    unfold holeRadius
    positivity
  have hin (b : c.BoundaryCircle c') (z : ℂ) (hz : ‖z‖ ≤ holeRadius c c') :
      ‖(holeCentre c c' b : ℂ) + z‖ < 1 := by
    have hr4 : holeRadius c c' ≤ 1 / 4 := by
      unfold holeRadius
      gcongr
      linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Nat.card (c.BoundaryCircle c'))]
    have hc : |holeCentre c c' b| ≤ 1 / 2 := by
      unfold holeCentre
      have hi : ((Finite.equivFin (c.BoundaryCircle c') b : ℕ) : ℝ) <
          Nat.card (c.BoundaryCircle c') + 1 := by
        have := (Finite.equivFin (c.BoundaryCircle c') b).2
        exact_mod_cast Nat.lt_succ_of_lt this
      set n : ℝ := Nat.card (c.BoundaryCircle c') + 1
      set i := (Finite.equivFin (c.BoundaryCircle c') b : ℕ)
      have hn : 0 < n := by positivity
      have h0 : (0 : ℝ) ≤ i / n := by positivity
      have h1 : (i : ℝ) / n ≤ 1 := (div_le_one hn).2 hi.le
      rw [abs_le]
      constructor <;> linarith
    calc ‖(holeCentre c c' b : ℂ) + z‖ ≤ ‖(holeCentre c c' b : ℂ)‖ + ‖z‖ := norm_add_le _ _
      _ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have hsep (b b' : c.BoundaryCircle c') (h : b ≠ b') :
      4 * holeRadius c c' ≤ |holeCentre c c' b - holeCentre c c' b'| := by
    unfold holeCentre holeRadius
    set n : ℝ := Nat.card (c.BoundaryCircle c') + 1
    have hn : 0 < n := by positivity
    set i := (Finite.equivFin (c.BoundaryCircle c') b : ℕ)
    set i' := (Finite.equivFin (c.BoundaryCircle c') b' : ℕ)
    have hii : i ≠ i' := fun e => h ((Finite.equivFin _).injective (Fin.ext e))
    have h1 : (1 : ℝ) ≤ |(i : ℝ) - i'| := by
      rcases Nat.lt_or_gt_of_ne hii with hl | hl
      · have : ((i + 1 : ℕ) : ℝ) ≤ i' := by exact_mod_cast hl
        push_cast at this
        exact le_abs.2 (.inr (by linarith))
      · have : ((i' + 1 : ℕ) : ℝ) ≤ i := by exact_mod_cast hl
        push_cast at this
        exact le_abs.2 (.inl (by linarith))
    have e : (i : ℝ) / n - 1 / 2 - ((i' : ℝ) / n - 1 / 2) = ((i : ℝ) - i') / n := by ring
    have e' : 4 * (1 / (4 * n)) = 1 / n := by field_simp
    rw [e, e', abs_div, abs_of_pos hn]
    exact div_le_div_of_nonneg_right h1 hn.le
  fun (b, z) => ⟨S.comp b, Quotient.mk _ ⟨holeCentre c c' b + holeRadius c c' * z, by
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (hin b _ ?_).le
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr]⟩, by
      intro b' _ w hw heq
      have hz : ‖(holeRadius c c' : ℂ) * z‖ = holeRadius c c' := by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr]
      have hw1 : ‖(w : ℂ)‖ < 1 := by
        have := hin b' ((w : ℂ) - holeCentre c c' b') hw.le
        rwa [add_sub_cancel] at this
      have hp1 := hin b ((holeRadius c c' : ℂ) * z) hz.le
      have hk : Canon.Skein.polygonCode _ w = Canon.Skein.polygonCode _ _ := Quotient.exact heq
      simp only [Canon.Skein.polygonCode, hw1, hp1, if_true, Sum.inl.injEq] at hk
      rw [hk] at hw
      by_cases hb : b = b'
      · subst hb
        rw [add_sub_cancel_left, hz] at hw
        exact lt_irrefl _ hw
      · have h4 := hsep b b' hb
        have : ‖((holeCentre c c' b - holeCentre c c' b' : ℝ) : ℂ)‖ ≤
            ‖(holeCentre c c' b : ℂ) + holeRadius c c' * z - holeCentre c c' b'‖ +
              ‖(holeRadius c c' : ℂ) * z‖ := by
          refine le_trans (le_of_eq ?_) (norm_sub_le _ _)
          push_cast
          ring_nf
        rw [Complex.norm_real, Real.norm_eq_abs, hz] at this
        linarith⟩

end TwoCobordism
