/-
Tests for the obstruction cocycle of a principal circle bundle.
-/
import Canon.Lemmas.Links2.CircleBundle.Angle
import Canon.Lemmas.Links2.CircleBundle.Extension
import Canon.Lemmas.Topology.PrincipalBundleOfSlice
import Canon.Published2.CircleBundle.Obstruction
import Mathlib.Analysis.Complex.Tietze

/-!
# Tests for the obstruction cocycle of a principal circle bundle

* Every principal circle bundle has a section over the 1-skeleton, and each such section has exactly
  one obstruction cocycle.
* On a triangle it is zero exactly when the section over the three sides extends to the triangle.
* The obstruction cocycle is closed, and its class does not depend on the section.
* A section of the whole bundle, turned along each path by a number of full turns, has the
  coboundary of these numbers as its obstruction cocycle.
* Over a sphere made of two triangles with the same sides the cocycle gives the number of turns of
  the gluing function.  So on a bundle with a section it has the same value on both triangles.  On
  the Hopf bundle the values differ by one for suitable triangles.
-/

namespace Published2.CircleBundle.ObstructionSanity

open AlgebraicTopology SingularSimplex stdSimplex CategoryTheory Simplicial

universe u v

variable {P : Type v} {X : Type u} [TopologicalSpace P] [TopologicalSpace X] [MulAction Circle P]
  {p : P → X} {s s' : C(stdSimplex ℝ (Fin 2), X) → C(stdSimplex ℝ (Fin 2), P)}
  {c c' : singularCochain X ℤ 2}

private theorem stdFace_vertex {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    stdFace i (vertex j) = vertex (S := ℝ) (i.succAbove j) :=
  map_vertex _ _

private theorem continuous_coord (i : Fin 2) :
    Continuous fun t : stdSimplex ℝ (Fin 2) ↦ t.1 i :=
  (continuous_apply i).comp continuous_subtype_val

/-- Turns in a free action are determined by their effect on a point. -/
private theorem exp_eq_of_smul_eq (hp : IsPrincipalBundle Circle p) {a b : ℝ} {q : P}
    (h : Circle.exp a • q = Circle.exp b • q) : Circle.exp a = Circle.exp b := by
  have := hp.eq_one_of_smul_eq (g := (Circle.exp b)⁻¹ * Circle.exp a) (p := q)
    (by rw [mul_smul, h, inv_smul_smul])
  exact (inv_mul_eq_one.1 this).symm

/-- The turns around the boundary of a triangle against two sections over the triangle differ by the
turns of the quotient of the sections. -/
private theorem sum_turn_eq (hp : IsPrincipalBundle Circle p)
    {σ : Fin 3 → C(stdSimplex ℝ (Fin 2), P)} {L L' : C(stdSimplex ℝ (Fin 3), P)}
    {θ θ' φ : Fin 3 → C(stdSimplex ℝ (Fin 2), ℝ)}
    (hθ : ∀ i t, σ i t = Circle.exp (2 * Real.pi * θ i t) • L (stdFace i t))
    (hθ' : ∀ i t, σ i t = Circle.exp (2 * Real.pi * θ' i t) • L' (stdFace i t))
    (hφ : ∀ i t, L' (stdFace i t) = Circle.exp (2 * Real.pi * φ i t) • L (stdFace i t)) :
    ∑ i : Fin 3, (-1) ^ (i : ℕ) * (θ i (vertex 1) - θ i (vertex 0)) =
      ∑ i : Fin 3, (-1) ^ (i : ℕ) * (θ' i (vertex 1) - θ' i (vertex 0)) +
        ∑ i : Fin 3, (-1) ^ (i : ℕ) * (φ i (vertex 1) - φ i (vertex 0)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := sub_eq_sub_of_exp (θ := θ i) (φ := θ' i + φ i) (fun t ↦ ?_) (vertex 0) (vertex 1)
  · rw [h, ContinuousMap.add_apply, ContinuousMap.add_apply]
    ring
  · refine exp_eq_of_smul_eq hp (q := L (stdFace i t)) ?_
    rw [← hθ i t, hθ' i t, hφ i t, smul_smul, ← Circle.exp_add, ← mul_add]
    rfl

/-- Value. On two triangles with the same sides, which form a sphere, the values of the obstruction
cocycle differ by the number of turns of the gluing function between sections over the triangles. -/
theorem sub_eq_gluing (h : IsObstructionCocycle p s c) {τ τ' : C(stdSimplex ℝ (Fin 3), X)}
    (hτ : ∀ i, τ.comp (stdFace i) = τ'.comp (stdFace i)) {L L' : C(stdSimplex ℝ (Fin 3), P)}
    (hL : ∀ x, p (L x) = τ x) (hL' : ∀ x, p (L' x) = τ' x)
    {φ : Fin 3 → C(stdSimplex ℝ (Fin 2), ℝ)}
    (hφ : ∀ i t, L' (stdFace i t) = Circle.exp (2 * Real.pi * φ i t) • L (stdFace i t)) :
    ((c (ofMap τ) - c (ofMap τ') : ℤ) : ℝ) =
      ∑ i : Fin 3, (-1) ^ (i : ℕ) * (φ i (vertex 1) - φ i (vertex 0)) := by
  choose θ hθ using fun i : Fin 3 ↦ exists_angle h.isPrincipalBundle (L.comp (stdFace i))
    (s (τ.comp (stdFace i))) fun t ↦ (hL _).trans (h.proj_apply (τ.comp (stdFace i)) t).symm
  choose θ' hθ' using fun i : Fin 3 ↦ exists_angle h.isPrincipalBundle (L'.comp (stdFace i))
    (s (τ'.comp (stdFace i))) fun t ↦ (hL' _).trans (h.proj_apply (τ'.comp (stdFace i)) t).symm
  rw [Int.cast_sub, h.eq_sum τ L hL θ hθ, h.eq_sum τ' L' hL' θ' hθ', sub_eq_iff_eq_add',
    sum_turn_eq h.isPrincipalBundle hθ (fun i t ↦ ?_) hφ]
  rw [hτ i]
  exact hθ' i t

/-- A failure. A cochain with different values on two triangles with the same sides is not the
obstruction cocycle of a bundle that has a section. -/
theorem not_isObstructionCocycle_of_ne {f : C(X, P)} (hf : ∀ x, p (f x) = x)
    {τ τ' : C(stdSimplex ℝ (Fin 3), X)} (hτ : ∀ i, τ.comp (stdFace i) = τ'.comp (stdFace i))
    (hc : c (ofMap τ) ≠ c (ofMap τ')) : ¬ IsObstructionCocycle p s c := by
  intro h
  have := sub_eq_gluing h hτ (L := f.comp τ) (L' := f.comp τ') (fun x ↦ hf _) (fun x ↦ hf _)
    (φ := 0) fun i t ↦ by
      have : τ (stdFace i t) = τ' (stdFace i t) := congrArg (fun g : C(_, X) ↦ g t) (hτ i)
      simp [this]
  refine hc (sub_eq_zero.1 (Int.cast_injective (α := ℝ) (this.trans ?_)))
  simp

/-- A failure. The fibres must be circles: the torus over a point, with the diagonal action, has no
obstruction cocycle. -/
theorem not_isObstructionCocycle_torus
    (s : C(stdSimplex ℝ (Fin 2), Unit) → C(stdSimplex ℝ (Fin 2), Circle × Circle))
    (c : singularCochain Unit ℤ 2) : ¬ IsObstructionCocycle (fun _ ↦ ()) s c := by
  intro h
  obtain ⟨g, hg⟩ := h.isPrincipalBundle.exists_smul_eq (p := (1, 1)) (q := (1, -1)) rfl
  have h1 : g = 1 := by simpa using congrArg Prod.fst hg
  have h2 : (1 : Circle) = -1 := by simpa [h1] using congrArg Prod.snd hg
  have h3 : (1 : ℂ) = -1 := by simpa using congrArg (fun z : Circle ↦ (z : ℂ)) h2
  norm_num at h3

/-- Where two sides of a triangle meet, the angles of a section over the 1-skeleton differ by full
turns. -/
private theorem exists_int_vertex (hp : IsPrincipalBundle Circle p)
    (hv : ∀ γ γ' i j, γ (vertex i) = γ' (vertex j) → s γ (vertex i) = s γ' (vertex j))
    {τ : C(stdSimplex ℝ (Fin 3), X)} {L : C(stdSimplex ℝ (Fin 3), P)}
    {θ : Fin 3 → C(stdSimplex ℝ (Fin 2), ℝ)}
    (hθ : ∀ i t, s (τ.comp (stdFace i)) t = Circle.exp (2 * Real.pi * θ i t) • L (stdFace i t))
    {i i' : Fin 3} {j j' : Fin 2} (e : i.succAbove j = i'.succAbove j') :
    ∃ k : ℤ, θ i (vertex j) = θ i' (vertex j') + k := by
  refine exp_eq_exp_iff.1 (exp_eq_of_smul_eq hp (q := L (vertex (i.succAbove j))) ?_)
  have h1 := hθ i (vertex j)
  have h2 := hθ i' (vertex j')
  rw [stdFace_vertex] at h1 h2
  rw [← h1, e, ← h2]
  refine hv _ _ _ _ ?_
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, stdFace_vertex, stdFace_vertex, e]

/-- Value. A section over the 1-skeleton has exactly one obstruction cocycle. -/
theorem existsUnique_isObstructionCocycle (hp : IsPrincipalBundle Circle p)
    (hs : ∀ γ t, p (s γ t) = γ t)
    (hv : ∀ γ γ' i j, γ (vertex i) = γ' (vertex j) → s γ (vertex i) = s γ' (vertex j)) :
    ∃! c : singularCochain X ℤ 2, IsObstructionCocycle p s c := by
  choose L hL using fun τ : C(stdSimplex ℝ (Fin 3), X) ↦ exists_lift hp τ
  choose θ hθ using fun (τ : C(stdSimplex ℝ (Fin 3), X)) (i : Fin 3) ↦ exists_angle hp
    ((L τ).comp (stdFace i)) (s (τ.comp (stdFace i))) fun t ↦
      (hL τ _).trans (hs (τ.comp (stdFace i)) t).symm
  have hint : ∀ τ, ∃ k : ℤ,
      (k : ℝ) = ∑ i : Fin 3, (-1) ^ (i : ℕ) * (θ τ i (vertex 1) - θ τ i (vertex 0)) := by
    intro τ
    have key (i i' : Fin 3) (j j' : Fin 2) (e : i.succAbove j = i'.succAbove j') :=
      exists_int_vertex hp hv (hθ τ) e
    obtain ⟨k, hk⟩ := key 0 1 1 1 rfl
    obtain ⟨l, hl⟩ := key 1 2 0 0 rfl
    obtain ⟨m, hm⟩ := key 2 0 1 0 rfl
    refine ⟨k + l + m, ?_⟩
    rw [Fin.sum_univ_three, hk, hl, hm, Fin.val_zero, Fin.val_one, Fin.val_two]
    push_cast
    ring
  choose k hk using hint
  have hc : IsObstructionCocycle p s fun σ ↦ k (toMap σ) := by
    refine ⟨hp, hs, hv, fun τ L' hL' θ' hθ' ↦ ?_⟩
    obtain ⟨ψ, hψ⟩ := exists_angle hp (L τ) L' fun x ↦ (hL τ x).trans (hL' x).symm
    have h := sum_turn_eq hp (hθ τ) hθ' (φ := fun i ↦ ψ.comp (stdFace i)) fun i t ↦ hψ _
    have h0 := sum_vertex_sub fun j ↦ ψ (vertex j)
    simp only [ContinuousMap.comp_apply, stdFace_vertex] at h
    rw [toMap_ofMap, hk, h, h0, add_zero]
  refine ⟨_, hc, fun c' hc' ↦ funext fun σ ↦ Int.cast_injective (α := ℝ) ?_⟩
  rw [← ofMap_toMap σ, hc'.eq_sum _ _ (hL _) _ (hθ _), toMap_ofMap, hk]

/-- Value. On a triangle the obstruction cocycle is zero exactly when there is a section over the
triangle that is the given one on the three sides. -/
theorem eq_zero_iff_exists_section (h : IsObstructionCocycle p s c)
    (τ : C(stdSimplex ℝ (Fin 3), X)) : c (ofMap τ) = 0 ↔ ∃ L : C(stdSimplex ℝ (Fin 3), P),
      (∀ x, p (L x) = τ x) ∧ ∀ i t, L (stdFace i t) = s (τ.comp (stdFace i)) t := by
  have hp := h.isPrincipalBundle
  constructor
  · intro h0
    obtain ⟨L, hL⟩ := exists_lift hp τ
    choose θ hθ using fun i : Fin 3 ↦ exists_angle hp (L.comp (stdFace i))
      (s (τ.comp (stdFace i))) fun t ↦ (hL _).trans (h.proj_apply (τ.comp (stdFace i)) t).symm
    have key (i i' : Fin 3) (j j' : Fin 2) (e : i.succAbove j = i'.succAbove j') :=
      exists_int_vertex hp h.apply_vertex hθ e
    obtain ⟨k, hk⟩ := key 0 1 1 1 rfl
    obtain ⟨l, hl⟩ := key 1 2 0 0 rfl
    obtain ⟨m, hm⟩ := key 2 0 1 0 rfl
    have hsum := h.eq_sum τ L hL θ hθ
    rw [h0, Int.cast_zero, Fin.sum_univ_three, hk, hl, hm, Fin.val_zero, Fin.val_one,
      Fin.val_two] at hsum
    have hsum : (k + l + m : ℝ) = 0 := by linarith
    let a : Fin 3 → ℤ := ![0, k, k + l]
    obtain ⟨F, hF⟩ := exists_extension (f := fun i ↦ θ i + ContinuousMap.const _ (a i : ℝ)) (by
      let w : Fin 3 → ℝ := ![θ 1 (vertex 0) + k, θ 0 (vertex 0), θ 0 (vertex 1)]
      have hw : ∀ (i : Fin 3) (j : Fin 2), θ i (vertex j) + a i = w (i.succAbove j) := by
        intro i j
        fin_cases i <;> fin_cases j <;> simp [a, w, Fin.succAbove, Fin.lt_def] <;> linarith
      intro i i' j j' e
      exact (hw i j).trans ((congrArg w e).trans (hw i' j').symm))
    have := hp.continuousSMul
    refine ⟨⟨fun x ↦ Circle.exp (2 * Real.pi * F x) • L x, by fun_prop⟩,
      fun x ↦ (hp.map_smul _ _).trans (hL x), fun i t ↦ ?_⟩
    refine (congrArg (· • L (stdFace i t)) ?_).trans (hθ i t).symm
    exact exp_eq_exp_iff.2 ⟨a i, hF i t⟩
  · rintro ⟨L, hL, hs⟩
    have := h.eq_sum τ L hL 0 fun i t ↦ by simp [hs]
    simpa using this

/-- An example. Every principal circle bundle has a section over the 1-skeleton and an obstruction
cocycle. -/
theorem exists_isObstructionCocycle (hp : IsPrincipalBundle Circle p) :
    ∃ (s : C(stdSimplex ℝ (Fin 2), X) → C(stdSimplex ℝ (Fin 2), P)) (c : singularCochain X ℤ 2),
      IsObstructionCocycle p s c := by
  choose v hv using hp.surjective
  have key : ∀ γ : C(stdSimplex ℝ (Fin 2), X), ∃ σ : C(stdSimplex ℝ (Fin 2), P),
      (∀ t, p (σ t) = γ t) ∧ ∀ i, σ (vertex i) = v (γ (vertex i)) := by
    intro γ
    obtain ⟨L, hL⟩ := exists_lift hp γ
    have ha : ∀ i : Fin 2, ∃ a : ℝ, Circle.exp a • L (vertex i) = v (γ (vertex i)) := fun i ↦ by
      obtain ⟨g, hg⟩ := hp.exists_smul_eq ((hL (vertex i)).trans (hv _).symm)
      exact ⟨Complex.arg (g : ℂ), by rw [Circle.exp_arg, hg]⟩
    choose a ha using ha
    have := hp.continuousSMul
    refine ⟨⟨fun t ↦ Circle.exp (a 0 * t.1 0 + a 1 * t.1 1) • L t, ?_⟩, fun t ↦ ?_, fun i ↦ ?_⟩
    · exact (Circle.exp.continuous.comp ((continuous_const.mul (continuous_coord 0)).add
        (continuous_const.mul (continuous_coord 1)))).smul L.continuous
    · exact (hp.map_smul _ _).trans (hL t)
    · refine Eq.trans ?_ (ha i)
      show Circle.exp (a 0 * (vertex i : stdSimplex ℝ (Fin 2)).1 0 +
        a 1 * (vertex i : stdSimplex ℝ (Fin 2)).1 1) • L (vertex i) = _
      fin_cases i <;> simp [vertex]
  choose s hs hsv using key
  obtain ⟨c, hc, -⟩ := existsUnique_isObstructionCocycle hp hs fun γ γ' i j h ↦ by rw [hsv, hsv, h]
  exact ⟨s, c, hc⟩

/-- Value. The obstruction cocycle is closed. -/
theorem singularCoboundary_eq_zero (h : IsObstructionCocycle p s c) :
    singularCoboundary ℤ X ℤ 2 c = 0 := by
  funext ρ
  obtain ⟨L, hL⟩ := exists_lift h.isPrincipalBundle (toMap ρ)
  let E (f : Fin 2 → Fin 4) : C(stdSimplex ℝ (Fin 2), stdSimplex ℝ (Fin 4)) :=
    ⟨stdSimplex.map f, continuous_map f⟩
  have hE (j : Fin 4) (i : Fin 3) :
      (stdFace j).comp (stdFace i) = E (j.succAbove ∘ i.succAbove) :=
    ContinuousMap.ext fun t ↦ map_comp_apply _ _ t
  choose θ hθ using fun f : Fin 2 → Fin 4 ↦ exists_angle h.isPrincipalBundle (L.comp (E f))
    (s ((toMap ρ).comp (E f))) fun t ↦ (hL _).trans (h.proj_apply ((toMap ρ).comp (E f)) t).symm
  have hj (j : Fin 4) : (c ((TopCat.toSSet.obj (TopCat.of X)).δ j ρ) : ℝ) =
      ∑ i : Fin 3, (-1) ^ (i : ℕ) * (θ (j.succAbove ∘ i.succAbove) (vertex 1) -
        θ (j.succAbove ∘ i.succAbove) (vertex 0)) := by
    rw [← ofMap_toMap ρ, δ_ofMap]
    refine h.eq_sum _ (L.comp (stdFace j)) (fun x ↦ hL _) (fun i ↦ θ (j.succAbove ∘ i.succAbove))
      fun i t ↦ ?_
    have := hθ (j.succAbove ∘ i.succAbove) t
    rw [← hE j i] at this
    exact this
  refine Int.cast_injective (α := ℝ) ?_
  show ((∑ j : Fin 4, ((-1) ^ (j : ℕ) : ℤ) • c ((TopCat.toSSet.obj (TopCat.of X)).δ j ρ) : ℤ) : ℝ) =
    ((0 : ℤ) : ℝ)
  have e0 : (1 : Fin 4).succAbove ∘ (0 : Fin 3).succAbove =
      (0 : Fin 4).succAbove ∘ (0 : Fin 3).succAbove := by decide
  have e1 : (2 : Fin 4).succAbove ∘ (0 : Fin 3).succAbove =
      (0 : Fin 4).succAbove ∘ (1 : Fin 3).succAbove := by decide
  have e2 : (3 : Fin 4).succAbove ∘ (0 : Fin 3).succAbove =
      (0 : Fin 4).succAbove ∘ (2 : Fin 3).succAbove := by decide
  have e3 : (2 : Fin 4).succAbove ∘ (1 : Fin 3).succAbove =
      (1 : Fin 4).succAbove ∘ (1 : Fin 3).succAbove := by decide
  have e4 : (3 : Fin 4).succAbove ∘ (1 : Fin 3).succAbove =
      (1 : Fin 4).succAbove ∘ (2 : Fin 3).succAbove := by decide
  have e5 : (3 : Fin 4).succAbove ∘ (2 : Fin 3).succAbove =
      (2 : Fin 4).succAbove ∘ (2 : Fin 3).succAbove := by decide
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, smul_eq_mul, Int.cast_add, Int.cast_mul, hj,
    Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl, e0, e1, e2, e3, e4,
    e5]
  push_cast
  ring

/-- Value. The class of the obstruction cocycle does not depend on the section over the
1-skeleton. -/
theorem sub_mem_singularCoboundaries (h : IsObstructionCocycle p s c)
    (h' : IsObstructionCocycle p s' c') : c' - c ∈ singularCoboundariesB ℤ X ℤ 2 := by
  have hp := h.isPrincipalBundle
  choose φ hφ using fun γ : C(stdSimplex ℝ (Fin 2), X) ↦ exists_angle hp (s γ) (s' γ) fun t ↦
    (h.proj_apply γ t).trans (h'.proj_apply γ t).symm
  let a (x : X) : ℝ := φ (ContinuousMap.const _ x) (vertex 0)
  have ha (γ : C(stdSimplex ℝ (Fin 2), X)) (i : Fin 2) :
      ∃ k : ℤ, φ γ (vertex i) = a (γ (vertex i)) + k := by
    refine exp_eq_exp_iff.1 (exp_eq_of_smul_eq hp (q := s γ (vertex i)) ?_)
    rw [← hφ γ, h.apply_vertex γ (ContinuousMap.const _ (γ (vertex i))) i 0 rfl, ← hφ]
    exact h'.apply_vertex _ _ _ _ rfl
  choose k hk using ha
  refine ⟨fun σ ↦ k (toMap σ) 1 - k (toMap σ) 0, funext fun τ ↦ Int.cast_injective (α := ℝ) ?_⟩
  obtain ⟨L, hL⟩ := exists_lift hp (toMap τ)
  choose θ hθ using fun i : Fin 3 ↦ exists_angle hp (L.comp (stdFace i))
    (s ((toMap τ).comp (stdFace i))) fun t ↦
      (hL _).trans (h.proj_apply ((toMap τ).comp (stdFace i)) t).symm
  have h1 := h.eq_sum _ L hL θ hθ
  have h2 := h'.eq_sum _ L hL (fun i ↦ θ i + φ ((toMap τ).comp (stdFace i))) fun i t ↦ by
    rw [hφ, hθ, smul_smul, ← Circle.exp_add, ← mul_add, add_comm]
    rfl
  have h3 := sum_vertex_sub fun j ↦ a (toMap τ (vertex j))
  have hδ (i : Fin 3) : toMap ((TopCat.toSSet.obj (TopCat.of X)).δ i τ) =
      (toMap τ).comp (stdFace i) := by
    conv_lhs => rw [← ofMap_toMap τ, δ_ofMap, toMap_ofMap]
    rfl
  show ((∑ i : Fin 3, ((-1) ^ (i : ℕ) : ℤ) •
    (k (toMap ((TopCat.toSSet.obj (TopCat.of X)).δ i τ)) 1 -
      k (toMap ((TopCat.toSSet.obj (TopCat.of X)).δ i τ)) 0) : ℤ) : ℝ) = ((c' τ - c τ : ℤ) : ℝ)
  rw [ofMap_toMap] at h1 h2
  rw [Int.cast_sub, h1, h2]
  simp only [hδ, ContinuousMap.add_apply, hk, ContinuousMap.comp_apply, stdFace_vertex,
    smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_neg,
    Int.cast_one] at h3 ⊢
  rw [← Finset.sum_sub_distrib, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← neg_eq_zero,
    ← Finset.sum_neg_distrib, ← h3]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Value. If a section `f` of the whole bundle is turned along each path by a number of full turns,
then the obstruction cocycle is the coboundary of these numbers; without turns it is zero. -/
theorem isObstructionCocycle_coboundary (hp : IsPrincipalBundle Circle p) {f : C(X, P)}
    (hf : ∀ x, p (f x) = x) (k : singularCochain X ℤ 1)
    (hs : ∀ γ t, s γ t = Circle.exp (2 * Real.pi * (k (ofMap γ) * t.1 1)) • f (γ t)) :
    IsObstructionCocycle p s (singularCoboundary ℤ X ℤ 1 k) := by
  have hv (γ : C(stdSimplex ℝ (Fin 2), X)) (i : Fin 2) : s γ (vertex i) = f (γ (vertex i)) := by
    have : Circle.exp (2 * Real.pi * (k (ofMap γ) * (vertex i : stdSimplex ℝ (Fin 2)).1 1)) =
        Circle.exp (2 * Real.pi * 0) := by
      refine exp_eq_exp_iff.2 ?_
      fin_cases i
      · exact ⟨0, by simp⟩
      · exact ⟨k (ofMap γ), by simp⟩
    rw [hs, this, mul_zero, Circle.exp_zero, one_smul]
  refine ⟨hp, fun γ t ↦ ?_, fun γ γ' i j h ↦ by rw [hv, hv, h], fun τ L hL θ hθ ↦ ?_⟩
  · rw [hs, hp.map_smul, hf]
  obtain ⟨ψ, hψ⟩ := exists_angle hp L (f.comp τ) fun x ↦ (hL x).trans (hf _).symm
  let κ (i : Fin 3) : C(stdSimplex ℝ (Fin 2), ℝ) :=
    ⟨fun t ↦ k (ofMap (τ.comp (stdFace i))) * t.1 1, continuous_const.mul (continuous_coord 1)⟩
  have h := sum_turn_eq hp hθ (θ' := κ) (L' := f.comp τ) (φ := fun i ↦ ψ.comp (stdFace i))
    (fun i t ↦ hs _ t) fun i t ↦ hψ _
  have h0 := sum_vertex_sub fun j ↦ ψ (vertex j)
  simp only [ContinuousMap.comp_apply, stdFace_vertex] at h
  rw [h, h0, add_zero]
  show ((∑ i : Fin 3, ((-1) ^ (i : ℕ) : ℤ) • k ((TopCat.toSSet.obj (TopCat.of X)).δ i (ofMap τ)) :
    ℤ) : ℝ) = _
  simp only [smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [δ_ofMap]
  simp [κ, vertex, stdFace]

section Hopf

open Metric

/-- The circle group acts on the unit sphere of `ℂ²`, here that of the maximum norm. -/
noncomputable local instance : MulAction Circle (sphere (0 : ℂ × ℂ) 1) where
  smul g x := ⟨g • x.1, by
    rw [mem_sphere_zero_iff_norm, Circle.smul_def, norm_smul, Circle.norm_coe, one_mul]
    exact norm_eq_of_mem_sphere x⟩
  one_smul x := Subtype.ext (one_smul _ _)
  mul_smul g h x := Subtype.ext (mul_smul _ _ _)

local instance : ContinuousSMul Circle (sphere (0 : ℂ × ℂ) 1) where
  continuous_smul := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_fst.smul (continuous_subtype_val.comp continuous_snd)

/-- An example. The Hopf bundle: the orbits of the circle group on the unit sphere of `ℂ²`. -/
theorem isPrincipalBundle_hopf : IsPrincipalBundle Circle
    (Quotient.mk (MulAction.orbitRel Circle (sphere (0 : ℂ × ℂ) 1))) := by
  refine IsPrincipalBundle.of_equivariant_charts fun p => ?_
  let u (z : ℂ) : Circle := Circle.exp (Complex.arg z)
  have hu (z : ℂ) (hz : z ≠ 0) : (u z : ℂ) = z / ‖z‖ := by
    rw [eq_div_iff (by simpa using hz), Circle.coe_exp, mul_comm, Complex.norm_mul_exp_arg_mul_I]
  have hc : ContinuousOn u {z | z ≠ 0} := by
    have he : Topology.IsInducing ((↑) : Circle → ℂ) := ⟨rfl⟩
    refine he.continuousOn_iff.2 (ContinuousOn.congr (f := fun z : ℂ => z / (‖z‖ : ℂ)) ?_ hu)
    exact continuousOn_id.div (by fun_prop) fun z hz => by simpa using hz
  have key (f : C(ℂ × ℂ, ℂ)) (hf : ∀ (g : Circle) x, f (g • x) = g * f x) (hp : f p.1 ≠ 0) :
      ∃ U : Set (sphere (0 : ℂ × ℂ) 1), IsOpen U ∧ p ∈ U ∧ (∀ g : Circle, ∀ q ∈ U, g • q ∈ U) ∧
        ∃ c : sphere (0 : ℂ × ℂ) 1 → Circle, ContinuousOn c U ∧
          ∀ g : Circle, ∀ q ∈ U, c (g • q) = g * c q := by
    refine ⟨{q | f q.1 ≠ 0}, isOpen_ne_fun (by fun_prop) continuous_const, hp, fun g q hq => ?_,
      fun q => u (f q.1), hc.comp (by fun_prop) fun q hq => hq, fun g q hq => ?_⟩
    · exact (hf g q.1).trans_ne (mul_ne_zero (Circle.coe_ne_zero g) hq)
    · refine (congrArg u (hf g q.1)).trans (Circle.coe_injective ?_)
      rw [Circle.coe_mul, hu _ hq, hu _ (mul_ne_zero (Circle.coe_ne_zero g) hq), norm_mul,
        Circle.norm_coe, one_mul, mul_div_assoc]
  have hp : p.1 ≠ 0 := ne_zero_of_mem_unit_sphere p
  by_cases h : p.1.1 = 0
  · exact key ContinuousMap.snd (fun _ _ => rfl) fun h' => hp (Prod.ext h h')
  · exact key ContinuousMap.fst (fun _ _ => rfl) h

/-- Value. In the Hopf bundle there are two triangles with the same sides, which form a sphere, on
which every obstruction cocycle has values that differ by one. -/
theorem exists_eq_add_one : ∃ τ τ' : C(stdSimplex ℝ (Fin 3),
      Quotient (MulAction.orbitRel Circle (sphere (0 : ℂ × ℂ) 1))),
    (∀ i, τ.comp (stdFace i) = τ'.comp (stdFace i)) ∧
      ∀ s c, IsObstructionCocycle (Quotient.mk (MulAction.orbitRel Circle (sphere (0 : ℂ × ℂ) 1)))
        s c → c (ofMap τ') = c (ofMap τ) + 1 := by
  let f : Fin 3 → C(stdSimplex ℝ (Fin 2), ℝ) :=
    ![0, 0, ⟨fun t => t.1 1, (continuous_apply 1).comp continuous_subtype_val⟩]
  let e (i : Fin 3) (t : stdSimplex ℝ (Fin 2)) : Circle := Circle.exp (2 * Real.pi * f i t)
  have he (i : Fin 3) (a : Fin 2) : e i (vertex a) = 1 := by
    fin_cases i <;> fin_cases a <;> simp [e, f, vertex]
  have := Set.instTietzeExtensionUnitClosedBall (𝕜 := ℂ) (E := ℂ)
  obtain ⟨b, hb⟩ := exists_extension (f := fun i => (⟨fun t => ⟨e i t,
    mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩, by fun_prop⟩ :
    C(_, closedBall (0 : ℂ) 1))) fun i j a b _ => Subtype.ext (by simp [he])
  let L : C(stdSimplex ℝ (Fin 3), sphere (0 : ℂ × ℂ) 1) := ⟨fun x => ⟨(1, b x), by
    simp [Prod.norm_def, mem_closedBall_zero_iff.1 (b x).2]⟩, by fun_prop⟩
  let L' : C(stdSimplex ℝ (Fin 3), sphere (0 : ℂ × ℂ) 1) := ⟨fun x => ⟨(star (b x : ℂ), 1), by
    simp [Prod.norm_def, mem_closedBall_zero_iff.1 (b x).2]⟩, by fun_prop⟩
  have hL (i : Fin 3) (t : stdSimplex ℝ (Fin 2)) :
      L' (stdFace i t) = (e i t)⁻¹ • L (stdFace i t) := by
    refine Subtype.ext ?_
    show (star (b (stdFace i t) : ℂ), (1 : ℂ)) = (e i t)⁻¹ • ((1 : ℂ), (b (stdFace i t) : ℂ))
    rw [hb, Circle.smul_def]
    exact Prod.ext (by simpa using (Circle.coe_inv_eq_conj (e i t)).symm) (by simp)
  let π : C(sphere (0 : ℂ × ℂ) 1, Quotient (MulAction.orbitRel Circle (sphere (0 : ℂ × ℂ) 1))) :=
    ⟨Quotient.mk _, continuous_quotient_mk'⟩
  have hτ (i : Fin 3) : (π.comp L).comp (stdFace i) = (π.comp L').comp (stdFace i) :=
    ContinuousMap.ext fun t => Quotient.sound ⟨e i t, by
      show e i t • L' (stdFace i t) = L (stdFace i t)
      rw [hL, smul_inv_smul]⟩
  refine ⟨π.comp L, π.comp L', hτ, fun s c h => ?_⟩
  have := sub_eq_gluing h hτ (L := L) (L' := L') (fun _ => rfl) (fun _ => rfl) (φ := fun i => -f i)
    fun i t => by rw [hL]; simp [e]
  have h1 : ((c (ofMap (π.comp L)) - c (ofMap (π.comp L')) : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) :=
    this.trans (by simp [Fin.sum_univ_three, f, vertex])
  have h2 := Int.cast_injective h1
  lia

/-- A failure. So the Hopf bundle has no section. -/
theorem not_exists_section_hopf :
    ¬ ∃ f : C(Quotient (MulAction.orbitRel Circle (sphere (0 : ℂ × ℂ) 1)), sphere (0 : ℂ × ℂ) 1),
      ∀ x, Quotient.mk _ (f x) = x := by
  rintro ⟨f, hf⟩
  obtain ⟨s, c, h⟩ := exists_isObstructionCocycle isPrincipalBundle_hopf
  obtain ⟨τ, τ', hτ, h'⟩ := exists_eq_add_one
  have h₁ := h' s c h
  exact not_isObstructionCocycle_of_ne hf hτ (by lia) h

end Hopf

end Published2.CircleBundle.ObstructionSanity
