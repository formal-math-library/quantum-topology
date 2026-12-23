/-
Tests for the orientation double cover of a triangulation.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.Interiors
import Canon.Published3.Triangulation.OrientableGluing
import Canon.Published3.Triangulation.OrientationCover

/-!
# Tests for the orientation double cover

* `Published3.OrientationCover.isOrientable`: the cover is orientable.
* `Published3.OrientationCover.ncard_fibre`: two points lie over a point inside a tetrahedron.
* `Published3.OrientationCover.exists_homeomorph`: the cover of an oriented gluing consists of two
  copies of it.
* `Published3.OrientationCover.connectedSpace`: the cover of a connected gluing that is not
  orientable is connected; `Published3.OrientationCover.connectedSpace_twisted` is an example.
-/

namespace Published3.OrientationCover

open Equiv Set TetrahedralGluing

universe u

/-- **The cover is orientable**, however its tetrahedra are numbered and their corners labelled. -/
theorem isOrientable {τ : Type u} {g : TetrahedralGluing τ} {m : ℕ} {L : TetrahedralGluing (Fin m)}
    (h : (orientationCover g).IsIso L) : IsOrientableGluing L.toPartialGluing := by
  obtain ⟨e, π, h⟩ := h
  refine ⟨fun i => Perm.sign (π (e.symm i)) * (e.symm i).2, fun f f' σ hf => ?_⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hf)
  obtain ⟨⟨x, a⟩, rfl⟩ : ∃ x : (τ × ℤˣ) × Fin 4, (e x.1, π x.1 x.2) = f :=
    ⟨(e.symm f.1, (π (e.symm f.1)).symm f.2), by simp⟩
  obtain ⟨h1, h2⟩ := h (x, a)
  rw [h1, h2]
  simp only [symm_apply_apply, Perm.sign_mul, Perm.sign_inv, orientationCover]
  generalize Perm.sign (π x) = p
  generalize Perm.sign (g.vertexMap (x.1, a)) = q
  generalize Perm.sign (π _) = r
  rcases Int.units_eq_one_or p with rfl | rfl <;> simp [mul_assoc]

/-- **Two points lie over a point inside a tetrahedron.** -/
theorem ncard_fibre {τ : Type u} (g : TetrahedralGluing τ) (t : τ) {y : stdSimplex ℝ (Fin 4)}
    (hy : ∀ a, (y : Fin 4 → ℝ) a ≠ 0) :
    {z | orientationCoverMap g z = Quot.mk g.Glued ⟨t, y⟩}.ncard = 2 := by
  have h : {z | orientationCoverMap g z = Quot.mk g.Glued ⟨t, y⟩} =
      {Quot.mk _ ⟨(t, 1), y⟩, Quot.mk _ ⟨(t, -1), y⟩} := by
    ext z
    obtain ⟨⟨⟨s, u⟩, w⟩, rfl⟩ := Quot.exists_rep z
    constructor
    · intro hz
      have h1 := eq_of_mk_eq_of_interior (p := ⟨t, y⟩) (q := ⟨s, w⟩) hy hz.symm
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj h1
      obtain rfl := eq_of_heq h2
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    · rintro (hz | hz) <;> rw [hz] <;> rfl
  rw [h, ncard_pair]
  intro h1
  have h2 : (1 : ℤˣ) = -1 := congrArg (fun p => p.1.2) (eq_of_mk_eq_of_interior
    (p := (⟨(t, 1), y⟩ : Σ _ : τ × ℤˣ, stdSimplex ℝ (Fin 4))) hy h1)
  exact absurd h2 (by decide)

/-- **The cover of an oriented gluing consists of two copies of it.** -/
theorem exists_homeomorph {n : ℕ} {g : TetrahedralGluing (Fin n)} {ε : Fin n → ℤˣ}
    (hε : IsGluingOrientation g.toPartialGluing ε) :
    ∃ e : (orientationCover g).space ≃ₜ g.space × ℤˣ, ∀ z, (e z).1 = orientationCoverMap g z := by
  have hε' : ∀ f : Fin n × Fin 4, ε (g.partner f).1 = -Perm.sign (g.vertexMap f) * ε f.1 :=
    fun f => hε f _ _ rfl
  let F : (orientationCover g).space → ℤˣ := Quot.lift (fun p => ε p.1.1 * p.1.2)
    fun p q ⟨a, _, hq, _⟩ => by
      rw [← hq]
      simp only [orientationCover, hε']
      rw [mul_mul_mul_comm, neg_mul_neg, Int.units_mul_self, one_mul]
  let G : ℤˣ → g.space → (orientationCover g).space := fun u =>
    Quot.map (fun p => ⟨(p.1, ε p.1 * u), p.2⟩) fun p q ⟨a, ha, hq, hc⟩ =>
      ⟨a, ha, Prod.ext hq (by rw [← hq]; simp only [orientationCover, hε', mul_assoc]), hc⟩
  have hmk : ∀ t : Fin n × ℤˣ, Continuous fun y : stdSimplex ℝ (Fin 4) =>
      (Quot.mk (orientationCover g).Glued ⟨t, y⟩ : (orientationCover g).space) := fun t =>
    continuous_quot_mk.comp (continuous_sigmaMk (σ := fun _ : Fin n × ℤˣ => stdSimplex ℝ (Fin 4)))
  have hmk' : ∀ t : Fin n, Continuous fun y : stdSimplex ℝ (Fin 4) =>
      (Quot.mk g.Glued ⟨t, y⟩ : g.space) := fun t =>
    continuous_quot_mk.comp (continuous_sigmaMk (σ := fun _ : Fin n => stdSimplex ℝ (Fin 4)))
  refine ⟨{ toFun := fun z => (orientationCoverMap g z, F z), invFun := fun x => G x.2 x.1,
            left_inv := ?_, right_inv := ?_, continuous_toFun := ?_, continuous_invFun := ?_ },
    fun _ => rfl⟩
  · rintro ⟨⟨t, u⟩, y⟩
    show Quot.mk _ (⟨(t, ε t * (ε t * u)), y⟩ : Σ _ : Fin n × ℤˣ, stdSimplex ℝ (Fin 4)) = _
    rw [← mul_assoc, Int.units_mul_self, one_mul]
  · rintro ⟨⟨t, y⟩, u⟩
    refine Prod.ext rfl ?_
    show ε t * (ε t * u) = u
    rw [← mul_assoc, Int.units_mul_self, one_mul]
  · exact (continuous_quot_lift _ (continuous_sigma fun t => hmk' t.1)).prodMk
      (continuous_quot_lift _ (continuous_sigma fun t =>
        (continuous_const : Continuous fun _ : stdSimplex ℝ (Fin 4) => ε t.1 * t.2)))
  · exact continuous_prod_of_discrete_right.2 fun u => show Continuous (G u) from
      continuous_quot_lift (f := fun p : Σ _ : Fin n, stdSimplex ℝ (Fin 4) =>
        (Quot.mk _ ⟨(p.1, ε p.1 * u), p.2⟩ : (orientationCover g).space)) _
        (continuous_sigma fun t => hmk (t, ε t * u))

/-- In a connected glued space a property that goes over to glued tetrahedra holds for all of them
or for none. -/
private theorem forall_or_forall_not {τ : Type u} {g : TetrahedralGluing τ}
    [PreconnectedSpace g.space] {P : τ → Prop} (hP : ∀ f, P (g.partner f).1 ↔ P f.1) :
    (∀ t, P t) ∨ ∀ t, ¬P t := by
  let V : Set g.space := {z | Quot.lift (fun p => P p.1) (fun p q ⟨a, _, hq, _⟩ =>
    propext (by rw [← hq]; exact (hP (p.1, a)).symm)) z}
  have hmem : ∀ t y, (Quot.mk g.Glued ⟨t, y⟩ ∈ V) = P t := fun _ _ => rfl
  have hV : IsClopen V := by
    constructor
    · rw [← isQuotientMap_quot_mk.isClosed_preimage, isClosed_sigma_iff]
      exact fun t => (isClosed_const : IsClosed {_y : stdSimplex ℝ (Fin 4) | P t})
    · rw [← isQuotientMap_quot_mk.isOpen_preimage, isOpen_sigma_iff]
      exact fun t => (isOpen_const : IsOpen {_y : stdSimplex ℝ (Fin 4) | P t})
  have y : stdSimplex ℝ (Fin 4) := ⟨_, single_mem_stdSimplex ℝ 0⟩
  refine (isClopen_iff.1 hV).symm.imp (fun h t => ?_) fun h t => ?_
  · rw [← hmem t y, h]
    trivial
  · rw [← hmem t y, h]
    exact id

/-- Glued tetrahedra have a point in common. -/
private theorem exists_mk_eq {τ : Type u} (g : TetrahedralGluing τ) (f : τ × Fin 4) :
    ∃ y z, Quot.mk g.Glued ⟨(g.partner f).1, z⟩ = Quot.mk g.Glued ⟨f.1, y⟩ := by
  let y : stdSimplex ℝ (Fin 4) := ⟨Pi.single (f.2 + 1) 1, single_mem_stdSimplex ℝ _⟩
  exact ⟨y, relabelPoint (g.vertexMap f)⁻¹ y,
    (Quot.sound ⟨f.2, Pi.single_eq_of_ne (by simp) _, rfl, fun c => by simp⟩).symm⟩

/-- **The cover of a connected gluing that is not orientable is connected.** -/
theorem connectedSpace {n : ℕ} {g : TetrahedralGluing (Fin n)} [ConnectedSpace g.space]
    (hg : ¬IsOrientableGluing g.toPartialGluing) : ConnectedSpace (orientationCover g).space := by
  have hne : Nonempty (orientationCover g).space := by
    obtain ⟨z⟩ := (inferInstance : Nonempty g.space)
    obtain ⟨⟨t, y⟩, -⟩ := Quot.exists_rep z
    exact ⟨Quot.mk _ ⟨(t, 1), y⟩⟩
  refine { toPreconnectedSpace := preconnectedSpace_iff_clopen.2 fun V hV => ?_, toNonempty := hne }
  have hconn : PreconnectedSpace (stdSimplex ℝ (Fin 4)) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin 4)).isPreconnected
  -- an open and closed set consists of whole tetrahedra
  let C : Fin n × ℤˣ → Prop := fun x => ∀ y, Quot.mk _ ⟨x, y⟩ ∈ V
  have hC : ∀ x y, Quot.mk _ ⟨x, y⟩ ∈ V ↔ C x := fun x y => by
    refine ⟨fun h => ?_, fun h => h y⟩
    have hcont : Continuous fun y : stdSimplex ℝ (Fin 4) =>
        (Quot.mk (orientationCover g).Glued ⟨x, y⟩ : (orientationCover g).space) :=
      continuous_quot_mk.comp
        (continuous_sigmaMk (σ := fun _ : Fin n × ℤˣ => stdSimplex ℝ (Fin 4)))
    rcases isClopen_iff.1 (hV.preimage hcont) with h0 | h0
    · exact absurd (h0.le h) (notMem_empty y)
    · exact fun z => h0.ge (mem_univ z)
  have hstep : ∀ f, C ((orientationCover g).partner f).1 ↔ C f.1 := fun f => by
    obtain ⟨y, z, h⟩ := exists_mk_eq (orientationCover g) f
    rw [← hC _ z, h, hC]
  have hs : ∀ f u, C ((g.partner f).1, -Perm.sign (g.vertexMap f) * u) ↔ C (f.1, u) :=
    fun f u => hstep ((f.1, u), f.2)
  have hP : ∀ f, (C ((g.partner f).1, 1) ↔ C ((g.partner f).1, -1)) ↔
      (C (f.1, 1) ↔ C (f.1, -1)) := fun f => by
    rw [← hs f 1, ← hs f (-1)]
    rcases Int.units_eq_one_or (Perm.sign (g.vertexMap f)) with h | h <;> simp [h, iff_comm]
  rcases forall_or_forall_not (P := fun t => C (t, 1) ↔ C (t, -1)) hP with h | h
  · have hQ : ∀ f, C ((g.partner f).1, 1) ↔ C (f.1, 1) := fun f => by
      rcases Int.units_eq_one_or (Perm.sign (g.vertexMap f)) with h' | h'
      · rw [h f.1, ← hs f (-1), h']
        simp
      · rw [← hs f 1, h']
        simp
    have hall : ∀ x : Fin n × ℤˣ, C x ↔ C (x.1, 1) := fun ⟨t, u⟩ => by
      rcases Int.units_eq_one_or u with rfl | rfl
      exacts [Iff.rfl, (h t).symm]
    refine (forall_or_forall_not (P := fun t => C (t, 1)) hQ).symm.imp (fun h' => ?_) fun h' => ?_
    · refine eq_empty_of_forall_notMem fun z hz => ?_
      obtain ⟨⟨x, y⟩, rfl⟩ := Quot.exists_rep z
      exact h' x.1 ((hall x).1 ((hC x y).1 hz))
    · refine eq_univ_of_forall fun z => ?_
      obtain ⟨⟨x, y⟩, rfl⟩ := Quot.exists_rep z
      exact (hC x y).2 ((hall x).2 (h' x.1))
  · classical
    refine absurd ⟨fun t => if C (t, 1) then 1 else -1, fun f f' σ hf => ?_⟩ hg
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hf)
    have h1 := h f.1
    have h2 := h (g.partner f).1
    have h3 := hs f 1
    rcases Int.units_eq_one_or (Perm.sign (g.vertexMap f)) with h' | h' <;> rw [h'] at h3 ⊢ <;>
      simp only [mul_one, neg_neg] at h3 <;> dsimp only <;> split_ifs <;>
      first | rfl | (exfalso; tauto)

/-- The even permutation `(0 1)(2 3)`. -/
abbrev evenPairing : Perm (Fin 4) := swap 0 1 * swap 2 3

/-- One tetrahedron, its faces glued in pairs by the even permutation `(0 1)(2 3)`. -/
def twisted : TetrahedralGluing (Fin 1) where
  partner f := (f.1, evenPairing f.2)
  vertexMap _ := evenPairing
  partner_partner f := Prod.ext rfl ((by decide : ∀ a, evenPairing (evenPairing a) = a) f.2)
  partner_ne f h := (by decide : ∀ a, evenPairing a ≠ a) f.2 (congrArg Prod.snd h)
  vertexMap_self _ := rfl
  vertexMap_partner _ := by decide

/-- This gluing is not orientable. -/
theorem not_isOrientableGluing_twisted : ¬IsOrientableGluing twisted.toPartialGluing := by
  rintro ⟨ε, hε⟩
  have h : ε 0 = -Perm.sign evenPairing * ε 0 := hε (0, 0) _ _ rfl
  rw [show Perm.sign evenPairing = 1 by decide] at h
  rcases Int.units_eq_one_or (ε 0) with h0 | h0 <;> rw [h0] at h <;> exact absurd h (by decide)

/-- **An example**: two copies of one tetrahedron make up the connected cover. -/
theorem connectedSpace_twisted : ConnectedSpace (orientationCover twisted).space := by
  have hconn : ConnectedSpace (stdSimplex ℝ (Fin 4)) :=
    isConnected_iff_connectedSpace.1 ⟨⟨_, single_mem_stdSimplex ℝ 0⟩,
      (convex_stdSimplex ℝ (Fin 4)).isPreconnected⟩
  have hsurj : Function.Surjective fun y : stdSimplex ℝ (Fin 4) =>
      (Quot.mk twisted.Glued ⟨0, y⟩ : twisted.space) := fun z => by
    obtain ⟨⟨t, y⟩, rfl⟩ := Quot.exists_rep z
    exact ⟨y, by rw [Subsingleton.elim t 0]⟩
  have : ConnectedSpace twisted.space := hsurj.connectedSpace (continuous_quot_mk.comp
    (continuous_sigmaMk (σ := fun _ : Fin 1 => stdSimplex ℝ (Fin 4))))
  exact connectedSpace not_isOrientableGluing_twisted

end Published3.OrientationCover
