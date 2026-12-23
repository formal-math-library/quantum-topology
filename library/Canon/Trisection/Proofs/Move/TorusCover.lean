/-
Plane covers of a torus, compared up to automorphisms of the lattice.
-/
import Canon.Bridge.Proofs.Waldhausen.GenusOne.TorusPlane
import Canon.Lemmas.Covering.ProdMap
import Canon.Other.Proofs.Lemmas.Topology.LoopDiscs

/-!
# Plane covers of a torus

A covering by the plane whose fibres are the cosets of the integer lattice reads the loops of the
torus as lattice vectors.  Two such coverings differ, up to homotopy, by an automorphism of the
lattice, so it does not matter with which of them a vector is read.  A map of the torus to the
circle has a degree on every vector; it has a real lift when all degrees vanish, and its degree
vanishes on a vector whose loop bounds a singular disc in a set over which the map extends.

## Main definitions and results

* `HandleCalculus.LoopBoundsIn s ℓ`: the loop `ℓ` bounds a singular disc in `s`.
* `HandleCalculus.IsLatticeCover P`: `P` is such a covering.
* `HandleCalculus.IsLatticeCover.exists_matching`: two coverings and their automorphism.
* `HandleCalculus.IsLatticeCover.exists_degree`: the degree of a map to the circle.
-/

open Set Function Metric Topology WaldhausenSphere Canon
open scoped Real

noncomputable section

namespace HandleCalculus

variable {S S' M : Type} [TopologicalSpace S] [TopologicalSpace S'] [TopologicalSpace M]

/-- The loop `ℓ` of period one bounds a singular disc in `s`. -/
def LoopBoundsIn (s : Set M) (ℓ : ℝ → M) : Prop :=
  ∃ D : ℂ → M, ContinuousOn D (closedBall 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, D z ∈ s) ∧
    ∀ t : ℝ, D (Complex.exp (2 * π * Complex.I * t)) = ℓ t

/-- A disc whose rim follows a loop on the unit interval is bounded by the loop. -/
theorem loopBoundsIn_of_unitInterval {D : ℂ → M} {s : Set M}
    (hD : ContinuousOn D (closedBall 0 1)) (hs : ∀ z ∈ closedBall (0 : ℂ) 1, D z ∈ s) {ℓ : ℝ → M}
    (ht : ∀ t : unitInterval, D (Complex.exp ((2 * π * t : ℝ) * Complex.I)) = ℓ t)
    (hp : Periodic ℓ 1) : LoopBoundsIn s ℓ := by
  refine ⟨D, hD, hs, fun t => ?_⟩
  rw [show ℓ t = ℓ (Int.fract t) by
    rw [← Int.self_sub_floor, ← mul_one (⌊t⌋ : ℝ)]
    exact (hp.sub_int_mul_eq _).symm,
    ← ht ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩]
  congr 1
  rw [show (2 * π * Complex.I * t : ℂ) =
      (2 * π * Int.fract t : ℝ) * Complex.I + (⌊t⌋ : ℂ) * (2 * π * Complex.I) by
    conv_lhs => rw [← Int.floor_add_fract t]
    push_cast
    ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- A covering by the plane whose fibres are the cosets of the integer lattice. -/
structure IsLatticeCover (P : ℝ × ℝ → S) : Prop where
  /-- It is a covering. -/
  isCoveringMap : IsCoveringMap P
  /-- Every point is covered. -/
  surjective : Surjective P
  /-- The fibres are the cosets of the lattice. -/
  apply_eq_iff : ∀ p q, P p = P q ↔ ∃ a : ℤ × ℤ, q = p + latticePoint a

/-- The angles of the torus in turns. -/
def torusExp (p : ℝ × ℝ) : Circle × Circle :=
  (Circle.exp (2 * π * p.1), Circle.exp (2 * π * p.2))

/-- The angles of the torus are a lattice cover. -/
theorem isLatticeCover_torusExp : IsLatticeCover torusExp where
  isCoveringMap := (Circle.isCoveringMap_exp.prodMap Circle.isCoveringMap_exp).comp_homeomorph
    ((Homeomorph.mulLeft₀ (2 * π) (by positivity)).prodCongr
      (Homeomorph.mulLeft₀ (2 * π) (by positivity)))
  surjective := fun z => by
    obtain ⟨x, hx⟩ := Circle.exp_surjective z.1
    obtain ⟨y, hy⟩ := Circle.exp_surjective z.2
    have h : ∀ u : ℝ, 2 * π * (u / (2 * π)) = u := fun u => mul_div_cancel₀ u (by positivity)
    exact ⟨(x / (2 * π), y / (2 * π)), Prod.ext (by simp [torusExp, h, hx])
      (by simp [torusExp, h, hy])⟩
  apply_eq_iff := fun p q => by
    have h : ∀ u v : ℝ, Circle.exp (2 * π * u) = Circle.exp (2 * π * v) ↔
        ∃ m : ℤ, v = u + m := fun u v => by
      rw [Circle.exp_eq_exp]
      refine ⟨fun ⟨m, hm⟩ => ⟨-m, ?_⟩, fun ⟨m, hm⟩ => ⟨-m, by rw [hm]; push_cast; ring⟩⟩
      have h2 : (2 * π) ≠ 0 := by positivity
      refine mul_left_cancel₀ h2 ?_
      push_cast
      linarith
    simp only [torusExp, Prod.mk.injEq, h]
    exact ⟨fun ⟨⟨a, ha⟩, b, hb⟩ => ⟨(a, b), Prod.ext ha hb⟩,
      fun ⟨a, ha⟩ => ⟨⟨a.1, congrArg Prod.fst ha⟩, a.2, congrArg Prod.snd ha⟩⟩

/-- A lattice point determines its vector. -/
theorem latticePoint_injective : Injective latticePoint := fun a b h =>
  Prod.ext (by simpa [latticePoint] using congrArg Prod.fst h)
    (by simpa [latticePoint] using congrArg Prod.snd h)

/-- Lattice points add. -/
theorem latticePoint_add (a b : ℤ × ℤ) :
    latticePoint (a + b) = latticePoint a + latticePoint b := by
  simp [latticePoint]

/-- The lattice automorphism of the plane on the ray of a lattice point. -/
theorem latticeEquiv_smul_latticePoint (L : (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ) (t : ℝ) (a : ℤ × ℤ) :
    latticeEquiv L (t • latticePoint a) = t • latticePoint (L a) := by
  rw [map_smul, latticeEquiv_latticePoint]

namespace IsLatticeCover

variable {P Q : ℝ × ℝ → S}

/-- Adding a lattice point does not change the image. -/
theorem apply_add (hP : IsLatticeCover P) (p : ℝ × ℝ) (a : ℤ × ℤ) :
    P (p + latticePoint a) = P p :=
  ((hP.apply_eq_iff _ _).2 ⟨a, rfl⟩).symm

/-- A homeomorphism carries a lattice cover to one. -/
theorem homeomorph_comp (hP : IsLatticeCover P) (e : S ≃ₜ S') : IsLatticeCover (e ∘ P) where
  isCoveringMap := hP.isCoveringMap.homeomorph_comp e
  surjective := e.surjective.comp hP.surjective
  apply_eq_iff p q := e.injective.eq_iff.trans (hP.apply_eq_iff p q)

/-- Spaces with lattice covers are homeomorphic. -/
theorem nonempty_homeomorph (hP : IsLatticeCover P) {R : ℝ × ℝ → S'} (hR : IsLatticeCover R) :
    Nonempty (S ≃ₜ S') := by
  let P' : C(ℝ × ℝ, S) := ⟨P, hP.isCoveringMap.continuous⟩
  let R' : C(ℝ × ℝ, S') := ⟨R, hR.isCoveringMap.continuous⟩
  have hqP : IsQuotientMap P' := hP.isCoveringMap.isQuotientMap hP.surjective
  have hqR : IsQuotientMap R' := hR.isCoveringMap.isQuotientMap hR.surjective
  have h1 : Function.FactorsThrough R' P' := fun p q e =>
    (hR.apply_eq_iff p q).2 ((hP.apply_eq_iff p q).1 e)
  have h2 : Function.FactorsThrough P' R' := fun p q e =>
    (hP.apply_eq_iff p q).2 ((hR.apply_eq_iff p q).1 e)
  have e1 : ∀ p, hqP.lift R' h1 (P p) = R p := fun p =>
    DFunLike.congr_fun (hqP.lift_comp R' h1) p
  have e2 : ∀ p, hqR.lift P' h2 (R p) = P p := fun p =>
    DFunLike.congr_fun (hqR.lift_comp P' h2) p
  refine ⟨{ toFun := hqP.lift R' h1
            invFun := hqR.lift P' h2
            left_inv := fun x => ?_
            right_inv := fun x => ?_
            continuous_toFun := ContinuousMap.continuous _
            continuous_invFun := ContinuousMap.continuous _ }⟩
  · obtain ⟨p, rfl⟩ := hP.surjective x
    rw [e1, e2]
  · obtain ⟨p, rfl⟩ := hR.surjective x
    rw [e2, e1]

/-- A map of the plane with the lattice as periods lifts to a map carrying the lattice by a
homomorphism. -/
theorem exists_lift (hP : IsLatticeCover P) (hQ : Continuous Q)
    (hper : ∀ p a, Q (p + latticePoint a) = Q p) :
    ∃ (θ : C(ℝ × ℝ, ℝ × ℝ)) (m : ℤ × ℤ → ℤ × ℤ), (∀ p, P (θ p) = Q p) ∧
      (∀ p a, θ (p + latticePoint a) = θ p + latticePoint (m a)) ∧
      ∀ a b, m (a + b) = m a + m b := by
  obtain ⟨e, he⟩ := hP.surjective (Q 0)
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := hP.isCoveringMap.existsUnique_continuousMap_lifts ⟨Q, hQ⟩ 0 e he
  have hθ' : ∀ p, P (θ p) = Q p := fun p => congrFun hθ p
  choose m hm using fun a => (hP.apply_eq_iff (θ 0) (θ (latticePoint a))).1
    (by rw [hθ', hθ', ← zero_add (latticePoint a), hper])
  have hadd : ∀ p a, θ (p + latticePoint a) = θ p + latticePoint (m a) := fun p a =>
    congrFun (hP.isCoveringMap.eq_of_comp_eq (g₁ := fun p => θ (p + latticePoint a))
      (g₂ := fun p => θ p + latticePoint (m a)) (by fun_prop) (by fun_prop)
      (funext fun p => by simp only [comp_apply, hθ', hper, hP.apply_add]) 0
      (by simp only [zero_add, hm])) p
  refine ⟨θ, m, hθ', hadd, fun a b => latticePoint_injective (add_left_cancel (a := θ 0) ?_)⟩
  rw [← hm, latticePoint_add, latticePoint_add, hadd, hm, add_assoc]

/-- The lifts in both directions carry the lattice by mutually inverse maps. -/
theorem apply_apply_eq (hP : IsLatticeCover P) {θ η : C(ℝ × ℝ, ℝ × ℝ)} {m n : ℤ × ℤ → ℤ × ℤ}
    (hθ : ∀ p, P (θ p) = Q p) (hη : ∀ p, Q (η p) = P p)
    (hm : ∀ p a, θ (p + latticePoint a) = θ p + latticePoint (m a))
    (hn : ∀ p a, η (p + latticePoint a) = η p + latticePoint (n a)) (a : ℤ × ℤ) :
    m (n a) = a := by
  have hPη : ∀ p, P (θ (η p)) = P p := fun p => (hθ _).trans (hη p)
  obtain ⟨c, hc⟩ := (hP.apply_eq_iff _ _).1 (hPη 0).symm
  have h : ∀ p, θ (η p) = p + latticePoint c := fun p =>
    congrFun (hP.isCoveringMap.eq_of_comp_eq (g₁ := fun p => θ (η p))
      (g₂ := fun p => p + latticePoint c) (by fun_prop) (by fun_prop)
      (funext fun p => by simp only [comp_apply, hPη, hP.apply_add]) 0 hc) p
  apply latticePoint_injective
  have h1 := h (0 + latticePoint a)
  rw [hn, hm, h 0] at h1
  simp only [zero_add] at h1
  rw [add_comm (latticePoint a)] at h1
  exact add_left_cancel h1

/-- Two lattice covers read the same loops by vectors that differ by an automorphism of the
lattice: where the loop of one vector bounds a disc, so does that of the other. -/
theorem exists_matching (hP : IsLatticeCover P) (hQ : IsLatticeCover Q) :
    ∃ L : (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ, ∀ (j : C(S, M)) (s : Set M), (∀ x, j x ∈ s) → ∀ a : ℤ × ℤ,
      LoopBoundsIn s (fun t => j (Q (t • latticePoint a))) →
        LoopBoundsIn s (fun t => j (P (t • latticePoint (L a)))) := by
  obtain ⟨θ, m, hθ, hm, hma⟩ := hP.exists_lift hQ.isCoveringMap.continuous hQ.apply_add
  obtain ⟨η, n, hη, hn, -⟩ := hQ.exists_lift hP.isCoveringMap.continuous hP.apply_add
  refine ⟨(AddEquiv.mk' ⟨m, n, fun a => hQ.apply_apply_eq hη hθ hn hm a,
    fun a => hP.apply_apply_eq hθ hη hm hn a⟩ hma).toIntLinearEquiv, fun j s hs a hD => ?_⟩
  obtain ⟨D, hD, hDs, hDt⟩ := hD
  let H : ℝ × ℝ → M := fun q =>
    j (P ((1 - q.1) • θ (q.2 • latticePoint a) + (q.1 * q.2) • latticePoint (m a)))
  have hp : ∀ u t, H (u, t + 1) = H (u, t) := fun u t => by
    show j _ = j _
    congr 1
    rw [add_smul t 1, one_smul, hm]
    conv_rhs => rw [← hP.apply_add _ (m a)]
    congr 1
    module
  obtain ⟨D', hD', hDs', hDt'⟩ := exists_disc_of_homotopy hD hDs (H := H)
    (j.continuous.comp (hP.isCoveringMap.continuous.comp (by fun_prop))) hp
    (fun _ => hs _) (fun t => by simp [H, hDt, hθ])
  exact ⟨D', hD', hDs', fun t => (hDt' t).trans (by simp [H]; rfl)⟩

omit [TopologicalSpace S] in
/-- The loop of the opposite vector bounds a disc where that of the vector does. -/
theorem loopBoundsIn_neg {s : Set M} {j : S → M} {a : ℤ × ℤ}
    (h : LoopBoundsIn s (fun t => j (P (t • latticePoint a)))) :
    LoopBoundsIn s (fun t => j (P (t • latticePoint (-a)))) := by
  obtain ⟨D, hD, hDs, hDt⟩ := h
  obtain ⟨D', hD', hDs', hDt'⟩ := exists_disc_reparam hD hDs
    (w := fun t : ℝ => Complex.exp (2 * π * Complex.I * ((-t : ℝ) : ℂ))) (by fun_prop)
    (fun t => by
      push_cast
      rw [show (2 * π * Complex.I * (-((t : ℂ) + 1)) : ℂ) = 2 * π * Complex.I * -(t : ℂ) +
        ((-1 : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring, Complex.exp_add,
        Complex.exp_int_mul_two_pi_mul_I, mul_one])
    (fun t => norm_exp_turn _)
  refine ⟨D', hD', hDs', fun t => (hDt' t).trans ((hDt (-t)).trans ?_)⟩
  simp [latticePoint]

/-- The degrees of a map to the circle on the vectors of the lattice. -/
theorem exists_degree (hP : IsLatticeCover P) (G : C(S, Circle)) :
    ∃ (θ : C(ℝ × ℝ, ℝ)) (N : ℤ × ℤ →+ ℤ), (∀ p, Circle.exp (θ p) = G (P p)) ∧
      ∀ p a, θ (p + latticePoint a) = θ p + N a * (2 * π) := by
  obtain ⟨e, he⟩ := Circle.exp_surjective (G (P 0))
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (G.comp ⟨P, hP.isCoveringMap.continuous⟩) 0 e he
  have hθ' : ∀ p, Circle.exp (θ p) = G (P p) := fun p => congrFun hθ p
  choose N hN using fun a => Circle.exp_eq_exp.1
    (show Circle.exp (θ (latticePoint a)) = Circle.exp (θ 0) by
      rw [hθ', hθ', ← zero_add (latticePoint a), hP.apply_add])
  have hadd : ∀ p a, θ (p + latticePoint a) = θ p + N a * (2 * π) := fun p a =>
    congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun p => θ (p + latticePoint a))
      (g₂ := fun p => θ p + N a * (2 * π)) (by fun_prop) (by fun_prop)
      (funext fun p => by
        simp only [comp_apply, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, hθ',
          hP.apply_add]) 0
      (by simp only [zero_add, hN])) p
  refine ⟨θ, AddMonoidHom.mk' N fun a b => ?_, hθ', hadd⟩
  have h1 := hN (a + b)
  rw [latticePoint_add, hadd, hN] at h1
  have h2 : (0 : ℝ) < 2 * π := by positivity
  have h3 : ((N (a + b) : ℤ) : ℝ) = ((N a + N b : ℤ) : ℝ) := by
    refine mul_right_cancel₀ h2.ne' ?_
    push_cast
    linarith
  exact_mod_cast h3

/-- A map to the circle without degrees has a real lift. -/
theorem exists_lift_of_degree_eq_zero (hP : IsLatticeCover P) {G : C(S, Circle)}
    {θ : C(ℝ × ℝ, ℝ)} {N : ℤ × ℤ →+ ℤ} (hθ : ∀ p, Circle.exp (θ p) = G (P p))
    (hN : ∀ p a, θ (p + latticePoint a) = θ p + N a * (2 * π)) (h0 : N = 0) :
    ∃ l : C(S, ℝ), ∀ x, Circle.exp (l x) = G x := by
  have hfac : Function.FactorsThrough θ (⟨P, hP.isCoveringMap.continuous⟩ : C(ℝ × ℝ, S)) :=
    fun p q hpq => by
      obtain ⟨a, rfl⟩ := (hP.apply_eq_iff p q).1 hpq
      simp [hN, h0]
  have hq : IsQuotientMap (⟨P, hP.isCoveringMap.continuous⟩ : C(ℝ × ℝ, S)) :=
    hP.isCoveringMap.isQuotientMap hP.surjective
  refine ⟨hq.lift θ hfac, fun x => ?_⟩
  obtain ⟨p, rfl⟩ := hP.surjective x
  rw [← hθ]
  exact congrArg Circle.exp (DFunLike.congr_fun (hq.lift_comp θ hfac) p)

/-- The degree vanishes on a vector whose loop bounds a disc in a set over which the map
extends. -/
theorem degree_eq_zero_of_loopBoundsIn {j : C(S, M)} {s : Set M}
    {G : M → Circle} (hG : ContinuousOn G s) {θ : C(ℝ × ℝ, ℝ)} {N : ℤ × ℤ →+ ℤ}
    (hθ : ∀ p, Circle.exp (θ p) = G (j (P p)))
    (hN : ∀ p a, θ (p + latticePoint a) = θ p + N a * (2 * π)) {a : ℤ × ℤ}
    (h : LoopBoundsIn s (fun t => j (P (t • latticePoint a)))) : N a = 0 := by
  obtain ⟨D, hD, hDs, hDt⟩ := h
  have hne : (closedBall (0 : ℂ) 1).Nonempty := nonempty_closedBall.2 zero_le_one
  have := (convex_closedBall (0 : ℂ) 1).contractibleSpace hne
  have := (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  have hc : ∀ t : ℝ, Complex.exp (2 * π * Complex.I * t) ∈ closedBall (0 : ℂ) 1 := fun t => by
    simpa using (norm_exp_turn t).le
  let f : C(closedBall (0 : ℂ) 1, Circle) :=
    ⟨fun z => G (D z), hG.comp_continuous (hD.domRestrict) fun z => hDs z z.2⟩
  let z : ℝ → closedBall (0 : ℂ) 1 := fun t => ⟨_, hc t⟩
  obtain ⟨l, ⟨hl0, hl⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f (z 0)
    (θ 0) (by
      show Circle.exp (θ 0) = G (D _)
      rw [hθ, hDt]
      simp only [zero_smul])
  have heq : (fun t : ℝ => θ (t • latticePoint a)) = fun t => l (z t) :=
    Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop)
      (l.continuous.comp (Continuous.subtype_mk (by fun_prop) _))
      (funext fun t => by
        show Circle.exp (θ _) = (Circle.exp ∘ l) (z t)
        rw [hθ, congrFun hl (z t)]
        exact congrArg G (hDt t).symm) 0 (by simp [hl0])
  have hz : z 1 = z 0 := Subtype.ext (by simp [z, Complex.exp_two_pi_mul_I])
  have h1 := (congrFun heq 1).trans ((congrArg l hz).trans (congrFun heq 0).symm)
  have h2 := hN 0 a
  simp only [zero_add, one_smul, zero_smul] at h1 h2
  rw [h1, left_eq_add, mul_eq_zero] at h2
  exact_mod_cast h2.resolve_right (by positivity)

end IsLatticeCover

end HandleCalculus

end
