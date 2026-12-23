/-
Tests of the intersection form and the signature of a combinatorial 4-manifold.
-/
import Canon.Lemmas.Inertia.QuadraticForm
import Canon.Lemmas.Topology.PiecewiseLinear.PuncturedProjectivePlane
import Canon.Lemmas.Topology.PiecewiseLinear.StandardSimplex
import Canon.Manifold.Signature
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.IntersectionForm
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Tests of the signature

The form takes the same value on cohomologous relative cocycles, so the signature is that of the
form on classes, and is negated by reversing the orientation. The punctured projective plane has a
line of relative classes on which the form is positive, so its signature is `1` and that of its
reverse is `-1`; the 4-simplex has none, so its signature is `0`; on a triangle, which has no
4-simplices, a cochain is fixed by one value.

The signature is that of a smooth manifold with the same relative classes and cup squares
(`isSignature_signature`).
-/

noncomputable section

open AlgebraicTopology Finset Module

namespace Geometry.SimplicialComplex

namespace IntersectionFormSanity

open PuncturedProjectivePlane

section General

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {W : SimplicialComplex ℝ E}

/-- Reversing the orientation negates the form. -/
theorem intersectionForm_reverse (ω : W.Orientation 4) :
    ω.reverse.intersectionForm = -ω.intersectionForm := by
  have h : ∑ᶠ v : {v : Fin 5 → E // W.IsOrderedFace v}, (ω.reverse.toFun v.1 : ℝ) • cupAt v.1 =
      (-1 : ℝ) • ∑ᶠ v : {v : Fin 5 → E // W.IsOrderedFace v}, (ω.toFun v.1 : ℝ) • cupAt v.1 := by
    refine Eq.trans (finsum_congr fun v => ?_) (smul_finsum (-1 : ℝ)
      fun v : {v : Fin 5 → E // W.IsOrderedFace v} => (ω.toFun v.1 : ℝ) • cupAt v.1).symm
    rw [smul_smul, neg_one_mul, ← Int.cast_neg]
    rfl
  ext φ
  rw [Orientation.intersectionForm, h]
  simp [Orientation.intersectionForm]

/-- Reversing the orientation negates the signature. -/
theorem signature_reverse (ω : W.Orientation 4) : ω.reverse.signature = -ω.signature := by
  rw [Orientation.signature, Orientation.signature, intersectionForm_reverse, sigPos_neg,
    sigNeg_neg]
  ring

/-- The ordered 4-simplices of a finite complex. -/
theorem finite_orderedFaces (hW : W.faces.Finite) {n : ℕ} :
    {v : Fin (n + 1) → E | W.IsOrderedFace v}.Finite := by
  refine ((Set.Finite.pi fun _ : Fin (n + 1) => hW.biUnion fun s _ => s.finite_toSet).subset ?_)
  intro v hv i _
  exact Set.mem_biUnion hv.2 (by simp)

/-- A listing with one vertex omitted is summed to zero against the orientation. -/
theorem sum_omit_first [Fintype {v : Fin 5 → E // W.IsOrderedFace v}] (ω : W.Orientation 4)
    (f : (Fin 4 → E) → ℝ) (hf : ∀ g, (W.boundary 4).IsOrderedFace g → f g = 0) :
    ∑ v : {v : Fin 5 → E // W.IsOrderedFace v}, (ω.toFun v.1 : ℝ) * f (Fin.tail v.1) = 0 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun v : {v : Fin 5 → E // W.IsOrderedFace v} =>
    Fin.tail v.1) (t := univ.image fun v : {v : Fin 5 → E // W.IsOrderedFace v} => Fin.tail v.1)
    (fun v _ => mem_image_of_mem _ (mem_univ v))]
  refine Finset.sum_eq_zero fun g hg => ?_
  obtain ⟨v, -, rfl⟩ := mem_image.1 hg
  set g := Fin.tail v.1 with hgdef
  have hcons : ∀ x : {v : Fin 5 → E // W.IsOrderedFace v}, Fin.tail x.1 = g →
      x.1 = Fin.cons (x.1 0) g := fun x hx => by rw [← hx, Fin.cons_self_tail]
  have hgi : Function.Injective g := v.2.1.comp (Fin.succ_injective 4)
  have hgf : univ.image g ∈ W.faces := W.down_closed v.2.2
    (fun z hz => by
      obtain ⟨i, -, rfl⟩ := mem_image.1 hz
      exact mem_image_of_mem v.1 (mem_univ i.succ)) (univ_nonempty.image g)
  rw [Finset.sum_congr rfl fun x hx => show (ω.toFun x.1 : ℝ) * f (Fin.tail x.1) =
      (ω.toFun x.1 : ℝ) * f g by rw [(mem_filter.1 hx).2], ← Finset.sum_mul]
  by_cases hother : ∃ w : {v : Fin 5 → E // W.IsOrderedFace v}, w ≠ v ∧ Fin.tail w.1 = g
  · obtain ⟨w, hwv, hwg⟩ := hother
    have hopp : ∀ x y : {v : Fin 5 → E // W.IsOrderedFace v}, x ≠ y → Fin.tail x.1 = g →
        Fin.tail y.1 = g → ω.toFun x.1 = -ω.toFun y.1 := fun x y hxy hx hy => by
      rw [hcons x hx, hcons y hy]
      refine ω.opposite _ _ g (fun h => hxy (Subtype.ext ?_)) hgf (hcons x hx ▸ x.2)
        (hcons y hy ▸ y.2)
      rw [hcons x hx, hcons y hy, h]
    have hfib : univ.filter (fun x : {v : Fin 5 → E // W.IsOrderedFace v} =>
        Fin.tail x.1 = g) = {v, w} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      refine ⟨fun hx => ?_, fun h => by rcases h with rfl | rfl <;> [rfl; exact hwg]⟩
      by_contra hne
      push Not at hne
      have h1 := hopp v w (Ne.symm hwv) rfl hwg
      have h2 := hopp x v hne.1 hx rfl
      have h3 := hopp x w hne.2 hx hwg
      rcases ω.toFun_eq_one_or v.1 v.2 with h | h <;> omega
    rw [hfib, sum_pair (Ne.symm hwv), hopp v w (Ne.symm hwv) rfl hwg]
    simp
  · rw [hf g, mul_zero]
    refine ⟨hgi, hgf, univ.image g, hgf, Subset.rfl, by rw [card_image_of_injective _ hgi]; simp,
      univ.image v.1, ⟨v.2.2, fun z hz => ?_,
        by rw [card_image_of_injective _ v.2.1]; simp⟩, ?_⟩
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hz
      exact mem_image_of_mem v.1 (mem_univ i.succ)
    · rintro y ⟨hy, hgy, hyc⟩
      have hcard : (y \ univ.image g).card = 1 := by
        rw [card_sdiff_of_subset hgy, hyc, card_image_of_injective _ hgi]; simp
      obtain ⟨a, ha⟩ := card_eq_one.1 hcard
      have hy' : y = insert a (univ.image g) := by
        rw [← sdiff_union_of_subset hgy, ha, insert_eq]
      have ha' : a ∉ univ.image g := (mem_sdiff.1 (ha ▸ mem_singleton_self a)).2
      have himg : univ.image (Fin.cons a g : Fin 5 → E) = y := by
        rw [hy']
        ext z
        simp [Fin.exists_fin_succ, eq_comm]
      have hface : W.IsOrderedFace (Fin.cons a g : Fin 5 → E) :=
        ⟨Fin.cons_injective_iff.2 ⟨by simpa using ha', hgi⟩, himg.symm ▸ hy⟩
      have := not_not.1 fun h => hother ⟨⟨_, hface⟩, h, Fin.tail_cons _ _⟩
      rw [← himg, show (Fin.cons a g : Fin 5 → E) = v.1 from congrArg Subtype.val this]

/-- Reordering the listings multiplies a signed sum by the sign of the reordering. -/
theorem sum_reorder [Fintype {v : Fin 5 → E // W.IsOrderedFace v}] (ω : W.Orientation 4)
    (F : (Fin 5 → E) → ℝ) (π : Equiv.Perm (Fin 5)) :
    ∑ v : {v : Fin 5 → E // W.IsOrderedFace v}, (ω.toFun v.1 : ℝ) * F (v.1 ∘ π) =
      ((Equiv.Perm.sign π : ℤ) : ℝ) *
        ∑ v : {v : Fin 5 → E // W.IsOrderedFace v}, (ω.toFun v.1 : ℝ) * F v.1 := by
  have hp : ∀ (v : Fin 5 → E) (σ : Equiv.Perm (Fin 5)), W.IsOrderedFace v →
      W.IsOrderedFace (v ∘ σ) := fun v σ hv => by
    refine ⟨hv.1.comp σ.injective, ?_⟩
    rw [← image_image, image_univ_of_surjective σ.surjective]
    exact hv.2
  rw [mul_sum]
  refine Fintype.sum_equiv ⟨fun v => ⟨_, hp v.1 π v.2⟩, fun v => ⟨_, hp v.1 π.symm v.2⟩,
    fun v => Subtype.ext (funext fun i => by simp), fun v => Subtype.ext (funext fun i => by simp)⟩
    _ _ fun v => ?_
  show _ = _ * ((ω.toFun (v.1 ∘ π) : ℝ) * _)
  rw [ω.toFun_comp_perm, Int.cast_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

/-- A product that omits the vertex at one position is summed to zero. -/
theorem sum_omit [Fintype {v : Fin 5 → E // W.IsOrderedFace v}] (ω : W.Orientation 4) (j : Fin 5)
    (f : (Fin 4 → E) → ℝ) (hf : ∀ g, (W.boundary 4).IsOrderedFace g → f g = 0) :
    ∑ v : {v : Fin 5 → E // W.IsOrderedFace v},
      (ω.toFun v.1 : ℝ) * f (v.1 ∘ j.succAbove) = 0 := by
  have h : ∀ v : Fin 5 → E, v ∘ j.succAbove = Fin.tail (v ∘ ⇑j.cycleRange.symm) := fun v =>
    funext fun i => by simp [Fin.tail, Fin.cycleRange_symm_succ]
  simp only [h]
  rw [sum_reorder ω (fun v => f (Fin.tail v)), sum_omit_first ω f hf, mul_zero]

/-- A face of a boundary face is one. -/
theorem isOrderedFace_boundary_comp {g : Fin 4 → E} (hg : (W.boundary 4).IsOrderedFace g)
    {e : Fin 3 → Fin 4} (he : Function.Injective e) : (W.boundary 4).IsOrderedFace (g ∘ e) :=
  ⟨hg.1.comp he, (W.boundary 4).down_closed hg.2
    (fun z hz => by
      obtain ⟨i, -, rfl⟩ := mem_image.1 hz
      exact mem_image_of_mem g (mem_univ (e i))) (univ_nonempty.image _)⟩

/-- The form takes equal values on cohomologous cocycles. -/
theorem intersectionForm_add_coboundary (hW : W.faces.Finite) (ω : W.Orientation 4)
    (φ d : W.relativeTwoCocycles) (ψ : E → E → ℝ)
    (hd : ∀ v, W.IsOrderedFace v → d.1 v = ψ (v 1) (v 2) - ψ (v 0) (v 2) + ψ (v 0) (v 1)) :
    ω.intersectionForm (φ + d) = ω.intersectionForm φ := by
  classical
  have : Fintype {v : Fin 5 → E // W.IsOrderedFace v} := (finite_orderedFaces hW).fintype
  set T : ((Fin 3 → E) → ℝ) → ((Fin 3 → E) → ℝ) → ℝ := fun a b =>
    ∑ v : {v : Fin 5 → E // W.IsOrderedFace v},
      (ω.toFun v.1 : ℝ) * (a ![v.1 0, v.1 1, v.1 2] * b ![v.1 2, v.1 3, v.1 4]) with hT
  have hQ : ∀ χ : W.relativeTwoCocycles, ω.intersectionForm χ = (120 : ℝ)⁻¹ * T χ.1 χ.1 := by
    intro χ
    simp [Orientation.intersectionForm, cupAt, hT, finsum_eq_sum_of_fintype]
  have hsymm : ∀ a b : W.relativeTwoCocycles, T a.1 b.1 = T b.1 a.1 := by
    intro a b
    have hrev := sum_reorder ω
      (fun v => a.1 ![v 0, v 1, v 2] * b.1 ![v 2, v 3, v 4]) Fin.revPerm
    rw [show ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin 5)) : ℤ) : ℝ) = 1 by
      rw [show Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin 5)) = 1 by decide +kernel]
      simp, one_mul] at hrev
    rw [hT]
    refine hrev.symm.trans (Finset.sum_congr rfl fun v _ => ?_)
    have ha : a.1 ![v.1 4, v.1 3, v.1 2] = -a.1 ![v.1 2, v.1 3, v.1 4] := by
      rw [show (![v.1 4, v.1 3, v.1 2] : Fin 3 → E) =
        ![v.1 2, v.1 3, v.1 4] ∘ Equiv.swap (0 : Fin 3) 2 by funext i; fin_cases i <;> rfl,
        a.2.2.2.1]
      simp
    have hb : b.1 ![v.1 2, v.1 1, v.1 0] = -b.1 ![v.1 0, v.1 1, v.1 2] := by
      rw [show (![v.1 2, v.1 1, v.1 0] : Fin 3 → E) =
        ![v.1 0, v.1 1, v.1 2] ∘ Equiv.swap (0 : Fin 3) 2 by funext i; fin_cases i <;> rfl,
        b.2.2.2.1]
      simp
    show _ * (a.1 ![v.1 4, v.1 3, v.1 2] * b.1 ![v.1 2, v.1 1, v.1 0]) = _
    rw [ha, hb]
    ring
  have hzero : ∀ b : W.relativeTwoCocycles, T d.1 b.1 = 0 := by
    intro b
    have hom : ∀ (j : Fin 5) (e : Fin 3 → Fin 4), Function.Injective e →
        ∀ p q : Fin 4, ∑ v : {v : Fin 5 → E // W.IsOrderedFace v}, (ω.toFun v.1 : ℝ) *
          (ψ (v.1 (j.succAbove p)) (v.1 (j.succAbove q)) *
            b.1 ((v.1 ∘ j.succAbove) ∘ e)) = 0 := fun j e he p q =>
      sum_omit ω j (fun g => ψ (g p) (g q) * b.1 (g ∘ e)) fun g hg => by
        show _ * _ = (0 : ℝ)
        rw [b.2.2.1 _ (isOrderedFace_boundary_comp hg he), mul_zero]
    have h0 := hom 0 Fin.succ (Fin.succ_injective 3) 0 1
    have h1 := hom 1 Fin.succ (Fin.succ_injective 3) 0 1
    have h2 := hom 2 Fin.succ (Fin.succ_injective 3) 0 1
    have h3 := hom 3 Fin.succ (Fin.succ_injective 3) 0 1
    have h4 := hom 4 Fin.succ (Fin.succ_injective 3) 0 1
    rw [hT]
    have hexp : ∀ v : {v : Fin 5 → E // W.IsOrderedFace v},
        (ω.toFun v.1 : ℝ) * (d.1 ![v.1 0, v.1 1, v.1 2] * b.1 ![v.1 2, v.1 3, v.1 4]) =
          (ω.toFun v.1 : ℝ) * (ψ (v.1 1) (v.1 2) * b.1 ![v.1 2, v.1 3, v.1 4]) -
          (ω.toFun v.1 : ℝ) * (ψ (v.1 0) (v.1 2) * b.1 ![v.1 2, v.1 3, v.1 4]) +
          ((ω.toFun v.1 : ℝ) * (ψ (v.1 0) (v.1 1) * b.1 ![v.1 1, v.1 3, v.1 4]) -
           (ω.toFun v.1 : ℝ) * (ψ (v.1 0) (v.1 1) * b.1 ![v.1 1, v.1 2, v.1 4]) +
           (ω.toFun v.1 : ℝ) * (ψ (v.1 0) (v.1 1) * b.1 ![v.1 1, v.1 2, v.1 3])) := by
      intro v
      have hsub : ∀ {n : ℕ} (e : Fin (n + 1) → Fin 5), Function.Injective e →
          W.IsOrderedFace (v.1 ∘ e) := fun e he => ⟨v.2.1.comp he, W.down_closed v.2.2
        (fun z hz => by
          obtain ⟨i, -, rfl⟩ := mem_image.1 hz
          exact mem_image_of_mem v.1 (mem_univ (e i))) (univ_nonempty.image _)⟩
      have hv3 : W.IsOrderedFace ![v.1 0, v.1 1, v.1 2] := by
        convert hsub (![0, 1, 2] : Fin 3 → Fin 5) (by decide) using 1
        funext i; fin_cases i <;> rfl
      have hd' : d.1 ![v.1 0, v.1 1, v.1 2] =
          ψ (v.1 1) (v.1 2) - ψ (v.1 0) (v.1 2) + ψ (v.1 0) (v.1 1) := hd _ hv3
      have hc := b.2.2.2.2 _ (hsub Fin.succ (Fin.succ_injective 4))
      rw [Fin.sum_univ_four,
        show (v.1 ∘ Fin.succ) ∘ (0 : Fin 4).succAbove = ![v.1 2, v.1 3, v.1 4] by
          funext i; fin_cases i <;> rfl,
        show (v.1 ∘ Fin.succ) ∘ (1 : Fin 4).succAbove = ![v.1 1, v.1 3, v.1 4] by
          funext i; fin_cases i <;> rfl,
        show (v.1 ∘ Fin.succ) ∘ (2 : Fin 4).succAbove = ![v.1 1, v.1 2, v.1 4] by
          funext i; fin_cases i <;> rfl,
        show (v.1 ∘ Fin.succ) ∘ (3 : Fin 4).succAbove = ![v.1 1, v.1 2, v.1 3] by
          funext i; fin_cases i <;> rfl] at hc
      norm_num at hc
      rw [hd', show b.1 ![v.1 2, v.1 3, v.1 4] = b.1 ![v.1 1, v.1 3, v.1 4] -
        b.1 ![v.1 1, v.1 2, v.1 4] + b.1 ![v.1 1, v.1 2, v.1 3] by linarith]
      ring
    simp only [hexp, sum_add_distrib, sum_sub_distrib]
    rw [show (∑ v : {v : Fin 5 → E // W.IsOrderedFace v}, (ω.toFun v.1 : ℝ) *
          (ψ (v.1 1) (v.1 2) * b.1 ![v.1 2, v.1 3, v.1 4])) = 0 by
        convert h0 using 5 with v <;> first | rfl | (funext i; fin_cases i <;> rfl),
      show (∑ v : {v : Fin 5 → E // W.IsOrderedFace v}, (ω.toFun v.1 : ℝ) *
          (ψ (v.1 0) (v.1 2) * b.1 ![v.1 2, v.1 3, v.1 4])) = 0 by
        convert h1 using 5 with v <;> first | rfl | (funext i; fin_cases i <;> rfl),
      show (∑ v : {v : Fin 5 → E // W.IsOrderedFace v}, (ω.toFun v.1 : ℝ) *
          (ψ (v.1 0) (v.1 1) * b.1 ![v.1 1, v.1 3, v.1 4])) = 0 by
        convert h2 using 5 with v <;> first | rfl | (funext i; fin_cases i <;> rfl),
      show (∑ v : {v : Fin 5 → E // W.IsOrderedFace v}, (ω.toFun v.1 : ℝ) *
          (ψ (v.1 0) (v.1 1) * b.1 ![v.1 1, v.1 2, v.1 4])) = 0 by
        convert h3 using 5 with v <;> first | rfl | (funext i; fin_cases i <;> rfl),
      show (∑ v : {v : Fin 5 → E // W.IsOrderedFace v}, (ω.toFun v.1 : ℝ) *
          (ψ (v.1 0) (v.1 1) * b.1 ![v.1 1, v.1 2, v.1 3])) = 0 by
        convert h4 using 5 with v <;> first | rfl | (funext i; fin_cases i <;> rfl)]
    ring
  have hadd : T (φ.1 + d.1) (φ.1 + d.1) =
      T φ.1 φ.1 + T φ.1 d.1 + (T d.1 φ.1 + T d.1 d.1) := by
    simp only [hT, ← sum_add_distrib, Pi.add_apply]
    exact sum_congr rfl fun v _ => by ring
  rw [hQ, hQ, Submodule.coe_add, hadd, hsymm φ d, hzero φ, hzero d]
  ring

/-- A finite complex has finitely many independent cocycles. -/
theorem finite_relativeTwoCocycles (hW : W.faces.Finite) :
    FiniteDimensional ℝ W.relativeTwoCocycles := by
  have : Finite {v : Fin 3 → E // W.IsOrderedFace v} :=
    (finite_orderedFaces hW (n := 2)).to_subtype
  refine Module.Finite.of_injective
    ((LinearMap.funLeft ℝ ℝ (Subtype.val : {v : Fin 3 → E // W.IsOrderedFace v} → _)).comp
      W.relativeTwoCocycles.subtype) fun φ χ h => ?_
  refine Subtype.ext (funext fun v => ?_)
  by_cases hv : W.IsOrderedFace v
  · exact congrFun h ⟨v, hv⟩
  · rw [φ.2.1 v hv, χ.2.1 v hv]

variable (W) in
/-- The coboundaries of the 1-cochains that vanish on the boundary, among the cocycles. -/
def relativeCoboundaries : Submodule ℝ W.relativeTwoCocycles where
  carrier := {d | ∃ ψ : E → E → ℝ,
    (∀ e : Fin 2 → E, (W.boundary 4).IsOrderedFace e → ψ (e 0) (e 1) = 0) ∧
      ∀ v, W.IsOrderedFace v → d.1 v = ψ (v 1) (v 2) - ψ (v 0) (v 2) + ψ (v 0) (v 1)}
  zero_mem' := ⟨0, fun _ _ => rfl, fun _ _ => by simp⟩
  add_mem' := by
    rintro d d' ⟨ψ, h, hd⟩ ⟨ψ', h', hd'⟩
    refine ⟨ψ + ψ', fun e he => by simp [h e he, h' e he], fun v hv => ?_⟩
    simp only [Submodule.coe_add, Pi.add_apply, hd v hv, hd' v hv]
    ring
  smul_mem' := by
    rintro c d ⟨ψ, h, hd⟩
    refine ⟨c • ψ, fun e he => by simp [h e he], fun v hv => ?_⟩
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, hd v hv]
    ring

/-- The index does not drop along a map that carries one form to another. -/
theorem sigPos_le_of_comp {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] [FiniteDimensional ℝ M] [FiniteDimensional ℝ N] {Q : QuadraticForm ℝ M}
    {Q' : QuadraticForm ℝ N} (f : M →ₗ[ℝ] N) (hf : ∀ x, Q' (f x) = Q x) :
    sigPos Q ≤ sigPos Q' := by
  obtain ⟨V, hV, hpos⟩ := exists_finrank_eq_sigPos_and_posDef Q
  have hinj : Function.Injective (f.comp V.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hne
    refine (hpos x hne).ne' ?_
    rw [QuadraticMap.restrict_apply, ← hf x.1]
    exact (congrArg Q' hx).trans (QuadraticMap.map_zero Q')
  rw [← hV, ← LinearMap.finrank_range_of_inj hinj]
  refine le_sigPos_of_posDef Q' ?_
  rintro ⟨y, x, rfl⟩ hy
  have hx : x ≠ 0 := fun h => hy (Subtype.ext (by simp [h]))
  show 0 < Q' (f x.1)
  rw [hf]
  exact hpos x hx

/-- A form and the one through which it factors have the same index. -/
theorem sigPos_eq_of_comp {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] [FiniteDimensional ℝ M] [FiniteDimensional ℝ N] {Q : QuadraticForm ℝ M}
    {Q' : QuadraticForm ℝ N} (f : M →ₗ[ℝ] N) (g : N →ₗ[ℝ] M) (hf : ∀ x, Q' (f x) = Q x)
    (hg : ∀ y, Q (g y) = Q' y) : sigPos Q = sigPos Q' :=
  le_antisymm (sigPos_le_of_comp f hf) (sigPos_le_of_comp g hg)

/-- The signature of a finite complex is that of its form on relative classes. -/
theorem signature_eq_classes (hW : W.faces.Finite) (ω : W.Orientation 4) :
    ∃ Q : QuadraticForm ℝ (W.relativeTwoCocycles ⧸ relativeCoboundaries W),
      (∀ φ, Q ((relativeCoboundaries W).mkQ φ) = ω.intersectionForm φ) ∧
        ω.signature = (sigPos Q : ℤ) - sigNeg Q := by
  have := finite_relativeTwoCocycles hW
  obtain ⟨s, hs⟩ := (relativeCoboundaries W).mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (relativeCoboundaries W).mkQ_surjective)
  have hQ : ∀ φ, ω.intersectionForm.comp s ((relativeCoboundaries W).mkQ φ) =
      ω.intersectionForm φ := fun φ => by
    obtain ⟨ψ, -, hd⟩ : s ((relativeCoboundaries W).mkQ φ) - φ ∈ relativeCoboundaries W := by
      refine (Submodule.Quotient.mk_eq_zero _).1 ?_
      show (relativeCoboundaries W).mkQ (_ - φ) = 0
      rw [map_sub,
        show (relativeCoboundaries W).mkQ (s ((relativeCoboundaries W).mkQ φ)) =
          (relativeCoboundaries W).mkQ φ from LinearMap.congr_fun hs _, sub_self]
    rw [QuadraticMap.comp_apply,
      ← intersectionForm_add_coboundary hW ω φ (s ((relativeCoboundaries W).mkQ φ) - φ) ψ hd,
      add_sub_cancel]
  refine ⟨ω.intersectionForm.comp s, hQ, ?_⟩
  rw [Orientation.signature,
    sigPos_eq_of_comp (Q' := ω.intersectionForm.comp s) (relativeCoboundaries W).mkQ s hQ
      fun y => rfl,
    show sigNeg ω.intersectionForm = sigNeg (ω.intersectionForm.comp s) from
      sigPos_eq_of_comp (Q' := -ω.intersectionForm.comp s) (relativeCoboundaries W).mkQ s
        (fun φ => congrArg Neg.neg (hQ φ)) fun y => rfl]

end General

section Smooth

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {W : SimplicialComplex ℝ E}
  {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {J : ModelWithCorners ℝ F H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold J 1 X]

/-- The signature of `W` is that of a smooth manifold `X` whose relative classes of degree two
correspond to those of `W`, cup squares on a fundamental cycle being values of the form. -/
theorem isSignature_signature (hW : W.faces.Finite) (ω : W.Orientation 4)
    {o : Manifold.Orientation J X} {z : singularChain X 4} (hz : Manifold.IsFundamentalCycle o z)
    (f : relativeCohomology ℝ X ℝ (J.boundary X) 2 ≃ₗ[ℝ]
      W.relativeTwoCocycles ⧸ relativeCoboundaries W)
    (hf : ∀ φ χ, f (Submodule.Quotient.mk φ) = Submodule.Quotient.mk χ →
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 φ.1 φ.1) z =
        ω.intersectionForm χ) :
    Manifold.IsSignature 1 o ω.signature := by
  obtain ⟨Q, hQ, hs⟩ := signature_eq_classes hW ω
  refine ⟨z, Q.comp f.toLinearMap, hz, fun φ => ?_, ?_⟩
  · obtain ⟨χ, hχ⟩ := (relativeCoboundaries W).mkQ_surjective (f (Submodule.Quotient.mk φ))
    refine Eq.trans ?_ (hf φ χ hχ.symm).symm
    rw [← hQ, hχ]
    rfl
  · have := finite_relativeTwoCocycles hW
    have := f.symm.finiteDimensional
    have h (Q' : QuadraticForm ℝ (W.relativeTwoCocycles ⧸ relativeCoboundaries W)) :
        sigPos (Q'.comp f.toLinearMap) = sigPos Q' :=
      sigPos_eq_of_comp f.toLinearMap f.symm.toLinearMap (fun _ => rfl) fun y =>
        congrArg Q' (f.apply_symm_apply y)
    rw [QuadraticForm.exists_basis_inertia_iff, hs, h Q]
    exact congrArg (fun n : ℕ => (sigPos Q : ℤ) - n) (h (-Q)).symm

end Smooth

/-- The cocycle of the punctured projective plane is a relative cocycle. -/
theorem cochain_mem : cochain ∈ complex.relativeTwoCocycles :=
  ⟨fun _ => cochain_not_face, fun _ => cochain_boundary, cochain_comp_perm,
    fun _ => coboundary_cochain⟩

/-- The form is `1` on the cocycle of the punctured projective plane. -/
theorem intersectionForm_cochain : orientation.intersectionForm ⟨cochain, cochain_mem⟩ = 1 := by
  have : Fintype {v : Fin 5 → Fin 8 →₀ ℝ // complex.IsOrderedFace v} :=
    Fintype.ofEquiv _ listEquiv
  simp only [Orientation.intersectionForm, LinearMap.BilinMap.toQuadraticMap_apply,
    LinearMap.compl₁₂_apply, Submodule.subtype_apply, finsum_eq_sum_of_fintype,
    LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply, cupAt, LinearMap.proj_apply,
    LinearMap.mul_apply', smul_eq_mul]
  rw [← listEquiv.sum_comp]
  have e : ∀ (k : Fin 16) (π : Equiv.Perm (Fin 5)) (a b c : Fin 5),
      cochain ![vert (facet k (π a)), vert (facet k (π b)), vert (facet k (π c))] =
        (value ![facet k (π a), facet k (π b), facet k (π c)] : ℝ) := fun k π a b c => by
    rw [← cochain_vert]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hs : ∀ (k : Fin 16) (π : Equiv.Perm (Fin 5)),
      orientation.toFun (vert ∘ facet k ∘ π) = facetSign k * (Equiv.Perm.sign π : ℤ) :=
    listingSign_facet
  have hl : ∀ p : Fin 16 × Equiv.Perm (Fin 5), (listEquiv p).1 = vert ∘ facet p.1 ∘ p.2 :=
    fun _ => rfl
  simp only [hl, hs]
  simp only [Function.comp_apply, e]
  have h := congrArg (Int.cast : ℤ → ℝ) sum_value_eq
  push_cast at h
  rw [Fintype.sum_prod_type]
  push_cast
  rw [h]
  norm_num

/-- Every relative cocycle of the punctured projective plane is a multiple of that one. -/
theorem exists_smul_cochain (χ : complex.relativeTwoCocycles) :
    ∃ c : ℝ, c • (⟨cochain, cochain_mem⟩ : complex.relativeTwoCocycles) = χ :=
  ⟨χ.1 (vert ∘ ![3, 4, 5]),
    Subtype.ext (eq_smul_cochain χ.2.1 χ.2.2.1 χ.2.2.2.1 χ.2.2.2.2).symm⟩

/-- The punctured projective plane has a line of relative cocycles. -/
theorem finrank_relativeTwoCocycles : finrank ℝ complex.relativeTwoCocycles = 1 :=
  finrank_eq_one (⟨cochain, cochain_mem⟩ : complex.relativeTwoCocycles)
    (fun h => by
      have h' := intersectionForm_cochain
      rw [h, QuadraticMap.map_zero] at h'
      exact zero_ne_one h')
    exists_smul_cochain

/-- The signature of the punctured projective plane is `1`. -/
theorem signature_orientation : orientation.signature = 1 := by
  have : Module.Finite ℝ complex.relativeTwoCocycles :=
    Module.finite_of_finrank_eq_succ finrank_relativeTwoCocycles
  have hpos : (orientation.intersectionForm.restrict ⊤).PosDef := by
    intro χ hχ
    obtain ⟨c, hcχ⟩ := exists_smul_cochain χ.1
    have hc : c ≠ 0 := fun h =>
      hχ (Subtype.ext (by rw [← hcχ, h, zero_smul, ZeroMemClass.coe_zero]))
    rw [QuadraticMap.restrict_apply, ← hcχ, QuadraticMap.map_smul, intersectionForm_cochain,
      smul_eq_mul, mul_one]
    exact mul_self_pos.2 hc
  have h1 := le_sigPos_of_posDef _ hpos
  rw [finrank_top, finrank_relativeTwoCocycles] at h1
  have h2 := sigPos_le_finrank orientation.intersectionForm
  have h3 := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := orientation.intersectionForm)
  rw [finrank_relativeTwoCocycles] at h2 h3
  rw [Orientation.signature]
  omega

/-- The signature of its reverse is `-1`. -/
theorem signature_reverse_orientation : orientation.reverse.signature = -1 := by
  rw [signature_reverse, signature_orientation]

/-- The 4-simplex has no relative 2-cocycle except zero. -/
theorem relativeTwoCocycles_simplex : (StandardSimplex.complex 4).relativeTwoCocycles = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun φ hφ => funext fun v => ?_
  by_cases hv : (StandardSimplex.complex 4).IsOrderedFace v
  · refine hφ.2.1 v ⟨hv.1, hv.2, ?_⟩
    have hsub := ((StandardSimplex.mem_faces 4 _).1 hv.2).1
    have hcard : (StandardSimplex.verts 4).card = 5 :=
      (card_image_of_injective _ fun i j h => by
        by_contra hne
        simpa [hne] using congrFun h i).trans (by simp)
    obtain ⟨u, hvu, hu, huc⟩ := exists_subsuperset_card_eq hsub
      (by rw [card_image_of_injective _ hv.1]; simp) (show 4 ≤ _ by rw [hcard]; norm_num)
    have hne : ∀ s : Finset (Fin 5 → ℝ), 0 < s.card → s ∉ ({∅} : Set _) := fun s hs h => by
      rw [Set.mem_singleton_iff.1 h, card_empty] at hs
      exact lt_irrefl 0 hs
    refine ⟨u, (StandardSimplex.mem_faces 4 u).2 ⟨hu, hne u (by omega)⟩, hvu, huc,
      StandardSimplex.verts 4, ⟨(StandardSimplex.mem_faces 4 _).2
        ⟨Subset.rfl, hne _ (by omega)⟩, hu, hcard⟩, ?_⟩
    rintro y ⟨hy, -, hyc⟩
    exact eq_of_subset_of_card_le ((StandardSimplex.mem_faces 4 y).1 hy).1 (by omega)
  · exact hφ.1 v hv

/-- The signature of the 4-simplex is `0`. -/
theorem signature_simplex : (StandardSimplex.orientation 4).signature = 0 := by
  have h0 : finrank ℝ (StandardSimplex.complex 4).relativeTwoCocycles = 0 := by
    rw [relativeTwoCocycles_simplex, finrank_bot]
  have h1 := sigPos_le_finrank (StandardSimplex.orientation 4).intersectionForm
  have h2 : sigNeg (StandardSimplex.orientation 4).intersectionForm ≤ 0 :=
    h0 ▸ sigPos_le_finrank (-(StandardSimplex.orientation 4).intersectionForm)
  rw [h0] at h1
  rw [Orientation.signature]
  omega

/-- On a triangle a cochain is fixed by its value on one listing. -/
theorem eq_zero_of_apply_triangle {φ : (Fin 3 → Fin 3 → ℝ) → ℝ}
    (hφ : φ ∈ (StandardSimplex.complex 2).relativeTwoCocycles)
    (h : φ (StandardSimplex.pos 2) = 0) : φ = 0 := by
  funext v
  by_cases hv : (StandardSimplex.complex 2).IsOrderedFace v
  · obtain ⟨π, rfl⟩ := StandardSimplex.exists_perm_of_isOrderedFace 2 hv
    rw [hφ.2.2.1, h, mul_zero, Pi.zero_apply]
  · exact hφ.1 v hv

end IntersectionFormSanity

end Geometry.SimplicialComplex

end
