/-
Tests of the map of the skein algebra of arcs and links onto its classical limit.
-/
import Canon.Lemmas.FurtherTheory.RogerYang.Curves
import Canon.Lemmas.FurtherTheory.RogerYang.EndExchange
import Canon.Lemmas.FurtherTheory.RogerYang.PunctureTripleValue
import Canon.Lemmas.FurtherTheory.RogerYang.Shadow
import Canon.Skein.RogerYang.ClassicalLimit.Projection
import Canon.Skein.RogerYang.ClassicalLimit.Sanity
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Tests of the map onto the classical limit

* The power `q ^ (1/2)` goes to `1` and the variable of a puncture to itself.
* Links go to their classes, stacking to the product and the empty link to the unit; there is no
  other semilinear map with these values.
* For a surjective change of coefficients the map is onto, with kernel that of the change times
  the module.
* The image of a link depends on its projection to the surface: two links over the same curves have
  equal images, whichever strand is over at a crossing and whichever end is higher at a puncture.
* The classical limit is the algebra of curves on the surface, a link going to its projection.
* Over `ℂ⟦h⟧[v^±]` with `q ^ (1/2) = exp (h / 8)` it sends `h` to `0` and `v` to `v`, and its
  kernel is the multiples of `h`.
* On the sphere with four punctures a loop around a puncture, `q + q⁻¹` in the skein algebra, goes
  to `2`, which is neither `0` nor the unit, and an arc between two punctures does not go to `0`.
-/

namespace Skein.RogerYang.ProjectionSanity

open Set FurtherTheory.RogerYang
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] LinkClass.monoid

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}
  (o : Manifold.Orientation (𝓡 2) Sbar) {R' R : Type*} [CommRing R'] [CommRing R]
  (f : R' →+* R) {s : R'ˣ} {u' : V → R'ˣ} {u : V → Rˣ}
  (hs : f s = 1) (hu : ∀ v, f (u' v) = u v)

/-- A link goes to its class. -/
theorem map_mk (L : Link V) :
    ClassicalLimit.projection o f hs hu (SkeinModule.mk o R' s u' L) =
      ClassicalLimit.mk o R u L := by
  refine Eq.trans (Submodule.liftQ_apply _ _ _) ?_
  show RingQuot.mkAlgHom R _
    (MonoidAlgebra.ofCoeff ((Finsupp.single (LinkClass.mk L) (1 : R')).mapRange f (map_zero f))) = _
  rw [Finsupp.mapRange_single, map_one, MonoidAlgebra.ofCoeff_single, ClassicalLimit.mk,
    MonoidAlgebra.of_apply]

/-- **Example.**  Over `ℂ` the identity is a change of coefficients at `q ^ (1/2) = 1`, whatever the
value of a puncture: for the plane with one puncture of value `2` the map sends the class of a link
in the skein module to its class in the classical limit. -/
theorem exists_identity :
    ∃ hs hu, ∀ L : Link ({0} : Set (EuclideanSpace ℝ (Fin 2))),
      ClassicalLimit.projection (s := 1) (u' := fun _ => Units.mk0 (2 : ℂ) two_ne_zero)
        (u := fun _ => Units.mk0 2 two_ne_zero) (Manifold.Orientation.euclidean 2) (RingHom.id ℂ)
        hs hu (SkeinModule.mk _ ℂ 1 _ L) = ClassicalLimit.mk _ ℂ _ L :=
  ⟨rfl, fun _ => rfl, fun L => map_mk _ _ _ _ L⟩

/-- The power `q ^ (1/2)` goes to `1`. -/
theorem map_root_smul (a : SkeinModule o R' s u') :
    ClassicalLimit.projection o f hs hu ((s : R') • a) = ClassicalLimit.projection o f hs hu a := by
  rw [map_smulₛₗ, hs, one_smul]

/-- The variable of a puncture goes to the variable of the same puncture. -/
theorem map_puncture_smul (v : V) (a : SkeinModule o R' s u') :
    ClassicalLimit.projection o f hs hu ((u' v : R') • a) =
      (u v : R) • ClassicalLimit.projection o f hs hu a := by
  rw [map_smulₛₗ, hu]

/-- Stacking goes to the product. -/
theorem map_stack (α β : Link V) :
    ClassicalLimit.projection o f hs hu (SkeinModule.mk o R' s u' (α.stack β)) =
      ClassicalLimit.projection o f hs hu (SkeinModule.mk o R' s u' α) *
        ClassicalLimit.projection o f hs hu (SkeinModule.mk o R' s u' β) := by
  rw [map_mk, map_mk, map_mk, ClassicalLimit.mk_stack]

/-- The empty link goes to the unit. -/
theorem map_empty :
    ClassicalLimit.projection o f hs hu (SkeinModule.mk o R' s u' (Link.empty V)) = 1 := by
  rw [map_mk, ClassicalLimit.mk_empty]

/-- For any product on the skein module that is given by stacking the map is multiplicative. -/
theorem map_mul
    (m : SkeinModule o R' s u' →ₗ[R'] SkeinModule o R' s u' →ₗ[R'] SkeinModule o R' s u')
    (hm : ∀ α β, m (SkeinModule.mk o R' s u' α) (SkeinModule.mk o R' s u' β) =
      SkeinModule.mk o R' s u' (α.stack β)) (a b : SkeinModule o R' s u') :
    ClassicalLimit.projection o f hs hu (m a b) =
      ClassicalLimit.projection o f hs hu a * ClassicalLimit.projection o f hs hu b := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  let p := ClassicalLimit.projection o f hs hu
  have hsingle : ∀ (L : Link V) (r : R'),
      (Submodule.Quotient.mk (Finsupp.single (LinkClass.mk L) r) : SkeinModule o R' s u') =
        r • SkeinModule.mk o R' s u' L := fun L r => by
    show _ = Submodule.Quotient.mk (r • Finsupp.single (LinkClass.mk L) 1)
    rw [Finsupp.smul_single_one]
  show p (m _ _) = p _ * p _
  induction x using Finsupp.induction_linear with
  | zero =>
    rw [Submodule.Quotient.mk_zero]
    show p (m 0 _) = p 0 * _
    exact ((congrArg p (LinearMap.map_zero₂ m _)).trans (_root_.map_zero p)).trans
      ((congrArg (· * _) (_root_.map_zero p)).trans (zero_mul _)).symm
  | add x x' h h' =>
    rw [Submodule.Quotient.mk_add]
    exact (congrArg p (LinearMap.map_add₂ m _ _ _)).trans ((map_add p _ _).trans
      ((congrArg₂ (· + ·) h h').trans (by rw [← add_mul]; exact congrArg (· * _) (map_add p _ _).symm)))
  | single c r =>
    induction c using Quot.ind with | _ α =>
    induction y using Finsupp.induction_linear with
    | zero =>
      rw [Submodule.Quotient.mk_zero]
      show p (m _ 0) = _ * p 0
      simp
    | add y y' h h' =>
      rw [Submodule.Quotient.mk_add]
      exact (congrArg p (map_add (m _) _ _)).trans ((map_add p _ _).trans
        ((congrArg₂ (· + ·) h h').trans (by rw [← mul_add]; exact congrArg (_ * ·) (map_add p _ _).symm)))
    | single d t =>
      induction d using Quot.ind with | _ β =>
      show p (m (Submodule.Quotient.mk (Finsupp.single (LinkClass.mk α) r))
        (Submodule.Quotient.mk (Finsupp.single (LinkClass.mk β) t))) =
        p (Submodule.Quotient.mk (Finsupp.single (LinkClass.mk α) r)) *
          p (Submodule.Quotient.mk (Finsupp.single (LinkClass.mk β) t))
      rw [hsingle, hsingle, LinearMap.map_smul₂, (m _).map_smul, hm, p.map_smulₛₗ, p.map_smulₛₗ,
        p.map_smulₛₗ, p.map_smulₛₗ]
      simp only [p, map_stack, smul_mul_smul_comm, smul_smul]

/-- There is no other semilinear map with these values on links. -/
theorem eq_projection (g : SkeinModule o R' s u' →ₛₗ[f] ClassicalLimit o R u)
    (hg : ∀ L, g (SkeinModule.mk o R' s u' L) = ClassicalLimit.mk o R u L) :
    g = ClassicalLimit.projection o f hs hu := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext fun c r => ?_)
  induction c using Quot.ind with | _ L =>
  have h : (Finsupp.single (LinkClass.mk L) r : LinkClass V →₀ R') =
      r • Finsupp.single (LinkClass.mk L) 1 := (Finsupp.smul_single_one _ _).symm
  have e : ∀ g : SkeinModule o R' s u' →ₛₗ[f] ClassicalLimit o R u,
      g (Submodule.Quotient.mk (Finsupp.single (LinkClass.mk L) r)) =
        f r • g (SkeinModule.mk o R' s u' L) := fun g => by
    rw [h]; exact g.map_smulₛₗ r (SkeinModule.mk o R' s u' L)
  exact (e g).trans ((congrArg (f r • ·) ((hg L).trans (map_mk o f hs hu L).symm)).trans (e _).symm)

/-- For a surjective change of coefficients the map is onto, with kernel that of the change times
the module. -/
theorem surjective_and_kernel (hf : Function.Surjective f) :
    Function.Surjective (ClassicalLimit.projection o f hs hu) ∧
      ∀ a, ClassicalLimit.projection o f hs hu a = 0 ↔
        a ∈ RingHom.ker f • (⊤ : Submodule R' (SkeinModule o R' s u')) := by
  obtain ⟨π, h1, h2, h3, h4⟩ := ClassicalLimit.exists_specialisation o R u f hf s u' hs hu
  let g : SkeinModule o R' s u' →ₛₗ[f] ClassicalLimit o R u := { π with map_smul' := h2 }
  rw [← eq_projection o f hs hu g h3]
  exact ⟨h1, h4⟩

/-- **Heights are forgotten.**  Let closed curves and arcs `K` of the surface have, away from the
punctures, finitely many crossings, all transversal and double.  Two links with vertical framing
over `K` have equal images, however their heights `H` and `H'` order the strands at the crossings,
when the ends at each puncture have one order. -/
theorem map_eq_of_heights [SigmaCompactSpace Sbar] (hV : V.Finite) {n m : ℕ}
    {K : Fin n ⊕ Fin m → ℝ → Sbar} {H H' : Fin n ⊕ Fin m → ℝ → ℝ} {r r' : ℝ}
    (hK : IsShadow V K) (hgen : IsGeneric V K) (h : IsLift K H r) (h' : IsLift K H' r')
    (hord : ∀ κ κ', ∀ t ∈ KRel.coreDom (n := n) (m := m) κ,
      ∀ t' ∈ KRel.coreDom (n := n) (m := m) κ', K κ t = K κ' t' → ¬KRel.SameParam κ κ' t t' →
        K κ t ∈ V → H κ t < H κ' t' → H' κ t < H' κ' t') :
    ClassicalLimit.projection o f hs hu (SkeinModule.mk o R' s u' (h.link hK)) =
      ClassicalLimit.projection o f hs hu (SkeinModule.mk o R' s u' (h'.link hK)) := by
  rw [map_mk, map_mk, h.mk_eq o R u hV hK hgen h' hord]

/-- **Exchanging two ends.**  Two links that agree outside a standard ball around a puncture, and
of which the second has the two strands of the first in the ball with their heights at the puncture
exchanged, have equal images. -/
theorem map_eq_of_exchange (hV : V.Finite) {v : Sbar} {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}
    (hφ : IsPunctureBall o V v φ) {L L' : Link V}
    (hL : L.1 ∩ φ '' standardBall = φ '' (punctureStrands ∩ standardBall))
    (hL' : L'.1 ∩ φ '' standardBall = φ '' (exchangedStrands ∩ standardBall))
    (hout : L.1 \ φ '' standardBall = L'.1 \ φ '' standardBall) :
    ClassicalLimit.projection o f hs hu (SkeinModule.mk o R' s u' L) =
      ClassicalLimit.projection o f hs hu (SkeinModule.mk o R' s u' L') := by
  rw [map_mk, map_mk, mk_eq_of_exchange R u hV hφ hL hL' hout]

/-- **Only the projection counts.**  On a punctured surface with a hyperbolic structure whose
reduced links span over `ℤ[v^±]`, two links with vertical framing over the same curves have equal
images, whatever their crossings and the heights of their ends at the punctures.  That reduced
links span on every punctured surface is proved with the statements. -/
theorem map_eq_of_projection {U : TopologicalSpace.Opens Sbar} {g n : ℕ}
    (hU : Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g n) (hn : 1 ≤ n)
    (hgn : 2 < 2 * g + n)
    {w : ↥(range (Subtype.val : U → Sbar))ᶜ →
      (AddMonoidAlgebra ℤ (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ))ˣ}
    (hw : ∀ v, (w v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1)
    (hspan : Submodule.span (AddMonoidAlgebra ℤ (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ))
      (Span.reducedSet (Subtype.val : U → Sbar) o _ 1 w) = ⊤)
    {u' : ↥(range (Subtype.val : U → Sbar))ᶜ → R'ˣ} {u : ↥(range (Subtype.val : U → Sbar))ᶜ → Rˣ}
    (hu : ∀ v, f (u' v) = u v) {L L' : Link (range (Subtype.val : U → Sbar))ᶜ} {p q : ℕ}
    {c c' : Fin p → ℝ × ℝ → Sbar × ℝ} {a a' : Fin q → ℝ × ℝ → Sbar × ℝ}
    (h : IsLinkParam (range (Subtype.val : U → Sbar))ᶜ c a) (e : L.1 = bandSystemSet c a)
    (h' : IsLinkParam (range (Subtype.val : U → Sbar))ᶜ c' a') (e' : L'.1 = bandSystemSet c' a')
    (hc : ∀ i x t, |t| ≤ 1 → (c i (x, t)).1 = (c' i (x, 0)).1 ∧ (c' i (x, t)).1 = (c' i (x, 0)).1)
    (ha : ∀ i, ∀ x ∈ bandRect, (a i x).1 = (a' i (x.1, 0)).1 ∧ (a' i x).1 = (a' i (x.1, 0)).1) :
    ClassicalLimit.projection o f hs hu (SkeinModule.mk o R' s u' L) =
      ClassicalLimit.projection o f hs hu (SkeinModule.mk o R' s u' L') := by
  rw [map_mk, map_mk, mk_eq_of_projection_of_span o hU hn hgn hw hspan u h e h' e' hc ha]

/-- **The target is the algebra of curves.**  On such a surface the classical limit is the algebra
`CurveAlgebra` with generators the generalized curves up to regular isotopy, union as product and
the four relations for curves, and the map sends a link to its projection. -/
theorem exists_algEquiv_curves {U : TopologicalSpace.Opens Sbar} {g n : ℕ}
    (hU : Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g n) (hn : 1 ≤ n)
    (hgn : 2 < 2 * g + n)
    {w : ↥(range (Subtype.val : U → Sbar))ᶜ →
      (AddMonoidAlgebra ℤ (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ))ˣ}
    (hw : ∀ v, (w v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1)
    (hspan : Submodule.span (AddMonoidAlgebra ℤ (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ))
      (Span.reducedSet (Subtype.val : U → Sbar) o _ 1 w) = ⊤)
    {u' : ↥(range (Subtype.val : U → Sbar))ᶜ → R'ˣ} {u : ↥(range (Subtype.val : U → Sbar))ᶜ → Rˣ}
    (hu : ∀ v, f (u' v) = u v) :
    ∃ e : ClassicalLimit o R u ≃ₐ[R] CurveAlgebra o R u, ∀ L,
      e (ClassicalLimit.projection o f hs hu (SkeinModule.mk o R' s u' L)) =
        CurveAlgebra.mk o R u L :=
  (exists_algEquiv_curveAlgebra_of_span o hU hn hgn hw hspan u).imp fun _ he L => by
    rw [map_mk, he]

section Series

variable (s₀ : (AddMonoidAlgebra (PowerSeries ℂ) (V →₀ ℤ))ˣ)
  (v₀ : V → (AddMonoidAlgebra (PowerSeries ℂ) (V →₀ ℤ))ˣ)
  (v₁ : V → (AddMonoidAlgebra ℂ (V →₀ ℤ))ˣ)

/-- **The map `p` of Roger and Yang.**  Over `ℂ⟦h⟧[v^±]` at `q ^ (1/2) = exp (h / 8)`, with
`h ↦ 0`: `h` goes to `0`, `v` to `v`, complex numbers to themselves, the map is onto and its
kernel is the multiples of `h`. -/
theorem powerSeries
    (hs₀ : s₀.val = AddMonoidAlgebra.single 0
      (PowerSeries.rescale (1 / 8 : ℂ) (PowerSeries.exp ℂ)))
    (hv₀ : ∀ v, (v₀ v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1)
    (hv₁ : ∀ v, (v₁ v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1) :
    let f := AddMonoidAlgebra.mapRingHom (V →₀ ℤ) (PowerSeries.constantCoeff (R := ℂ))
    let h : AddMonoidAlgebra (PowerSeries ℂ) (V →₀ ℤ) := AddMonoidAlgebra.single 0 PowerSeries.X
    ∃ (hs : f s₀.val = 1) (hu : ∀ v, f (v₀ v).val = (v₁ v).val),
      let p := ClassicalLimit.projection o f hs hu
      Function.Surjective p ∧ (∀ a, p (h • a) = 0) ∧
      (∀ v a, p ((v₀ v).val • a) = (v₁ v).val • p a) ∧
      (∀ (z : ℂ) a, p ((AddMonoidAlgebra.single 0 (PowerSeries.C z) :
          AddMonoidAlgebra (PowerSeries ℂ) (V →₀ ℤ)) • a) =
        (AddMonoidAlgebra.single 0 z : AddMonoidAlgebra ℂ (V →₀ ℤ)) • p a) ∧
      ∀ a, p a = 0 ↔ ∃ b, a = h • b := by
  intro f h
  have hs : f s₀.val = 1 := by
    simp [f, hs₀, AddMonoidAlgebra.one_def, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_rescale]
  have hu : ∀ v, f (v₀ v).val = (v₁ v).val := fun v => by simp [f, hv₀, hv₁]
  refine ⟨hs, hu, ?_⟩
  intro p
  have hf : Function.Surjective f := fun x => by
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, _root_.map_zero _⟩
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, _root_.map_add _ _ _⟩
    | single m c => exact ⟨.single m (PowerSeries.C c), by simp [f]⟩
  have ht : RingHom.ker f = Ideal.span {h} := by
    refine le_antisymm (fun r hr => ?_) ((Ideal.span_singleton_le_iff_mem _).2 (by simp [f, h]))
    rw [← AddMonoidAlgebra.sum_coeff_single r]
    refine Ideal.sum_mem _ fun m _ => ?_
    obtain ⟨c, hc⟩ := PowerSeries.X_dvd_iff.2
      (show PowerSeries.constantCoeff (r.coeff m) = 0 by
        simpa [f] using congrArg (fun x : AddMonoidAlgebra ℂ (V →₀ ℤ) => x.coeff m) hr)
    refine Ideal.mem_span_singleton'.2 ⟨.single m c, ?_⟩
    rw [AddMonoidAlgebra.single_mul_single, add_zero, mul_comm, ← hc]
  obtain ⟨hp, hk⟩ := surjective_and_kernel o f hs hu hf
  refine ⟨hp, fun a => ?_, fun v a => ?_, fun z a => ?_, fun a => (hk a).trans ?_⟩
  · rw [p.map_smulₛₗ, show f h = 0 by simp [f, h], zero_smul]
  · rw [p.map_smulₛₗ, hu]
  · rw [p.map_smulₛₗ]; simp [f]
  · rw [ht, Submodule.ideal_span_singleton_smul]
    refine ⟨fun hh => ?_, fun ⟨b, hb⟩ => hb ▸ Submodule.smul_mem_pointwise_smul b h ⊤ trivial⟩
    obtain ⟨b, -, hb⟩ := Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.1 hh
    exact ⟨b, hb.symm⟩

end Series

/-- **Example.**  On the sphere with four punctures, over `ℂ` at `q ^ (1/2) = 1`, a loop around a
puncture goes to `2` and the empty link to `1`, told apart by a character, so the map is not `0`
and not the augmentation. -/
theorem exists_value :
    ∃ (V : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (w : V → ℂˣ)
      (φ : ClassicalLimit (Manifold.sphereOrientation 2) ℂ w →ₐ[ℂ] ℂ) (P : Link V),
      V.ncard = 4 ∧
        φ (ClassicalLimit.projection (s := 1) (u' := w) (u := w) (Manifold.sphereOrientation 2)
          (RingHom.id ℂ) rfl (fun _ => rfl) (SkeinModule.mk _ ℂ 1 w P)) = 2 ∧
        φ (ClassicalLimit.projection (s := 1) (u' := w) (u := w) (Manifold.sphereOrientation 2)
          (RingHom.id ℂ) rfl (fun _ => rfl) (SkeinModule.mk _ ℂ 1 w (Link.empty V))) = 1 := by
  obtain ⟨V, w, φ, P, hV, -, -, h2, h1, -, -⟩ := ClassicalLimitSanity.exists_sphere_loop
  exact ⟨V, w, φ, P, hV, by rw [map_mk, h2], by rw [map_mk, h1]⟩

/-- **Arcs are kept.**  On a sphere with four punctures, over `ℂ` at `q ^ (1/2) = 1`, an arc between
two of the punctures does not go to `0`. -/
theorem exists_arc_value :
    ∃ (V : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (w : V → ℂˣ) (L : Link V)
      (a : ℝ × ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ),
      V.ncard = 4 ∧ IsLinkParam V (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a) ∧
        L.1 = bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a) ∧
        (a (0, 0)).1 ≠ (a (1, 0)).1 ∧
        ClassicalLimit.projection (s := 1) (u' := w) (u := w) (Manifold.sphereOrientation 2)
          (RingHom.id ℂ) rfl (fun _ => rfl) (SkeinModule.mk _ ℂ 1 w L) ≠ 0 := by
  obtain ⟨U, k, α, hU, hk, hα⟩ := exists_sphere_arc
  obtain ⟨-, F, E, T, -⟩ := hU.isLocallyPlanar_sphere le_rfl
  obtain ⟨x, -⟩ := Teichmuller.exists_point_lambdaLength hU T (y := fun _ => 1) fun _ => one_pos
  obtain ⟨w, -, φ, hφ⟩ :=
    ClassicalLimitSanity.exists_character (Manifold.sphereOrientation 2) hU (by norm_num) x
  refine ⟨_, w, α, _, hU.2.2.2, hα.1, hα.2.1, hk, fun h => ?_⟩
  rw [map_mk] at h
  have := hφ α _ _ _ _ hα
  rw [h, _root_.map_zero, classicalValue, Fin.prod_univ_zero, one_mul, Fin.prod_univ_one, arcValue,
    if_pos (Span.isIdealArc_of_ne hU.2.1.isEmbedding hα 0 hk)] at this
  exact Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne' this.symm

/-- **Example over power series.**  On the sphere with four punctures, over `ℂ⟦h⟧[v^±]`, the loop
around a puncture, which is `q + q⁻¹`, goes to `2`, and `2` is neither `0` nor `1`. -/
theorem exists_powerSeries_value :
    ∃ (V : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (s₀ : (AddMonoidAlgebra (PowerSeries ℂ) (V →₀ ℤ))ˣ)
      (v₀ : V → (AddMonoidAlgebra (PowerSeries ℂ) (V →₀ ℤ))ˣ)
      (v₁ : V → (AddMonoidAlgebra ℂ (V →₀ ℤ))ˣ)
      (hs : AddMonoidAlgebra.mapRingHom (V →₀ ℤ) (PowerSeries.constantCoeff (R := ℂ)) s₀.val = 1)
      (hu : ∀ v, AddMonoidAlgebra.mapRingHom (V →₀ ℤ) (PowerSeries.constantCoeff (R := ℂ))
        (v₀ v).val = (v₁ v).val) (P : Link V),
      V.ncard = 4 ∧
      s₀.val = AddMonoidAlgebra.single 0 (PowerSeries.rescale (1 / 8 : ℂ) (PowerSeries.exp ℂ)) ∧
      let p := ClassicalLimit.projection (Manifold.sphereOrientation 2) _ hs hu
      p (SkeinModule.mk _ _ s₀ v₀ P) = 2 ∧ p (SkeinModule.mk _ _ s₀ v₀ P) ≠ 0 ∧
        p (SkeinModule.mk _ _ s₀ v₀ P) ≠ 1 := by
  obtain ⟨U, hS, ⟨x⟩⟩ := ClassicalLimitSanity.exists_fourPuncturedSphere
  obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero (hS.2.2.2.trans_ne (by norm_num))
  obtain ⟨P, hP, -⟩ :=
    exists_isPunctureLoopUnion_empty (Manifold.sphereOrientation 2) hS.2.2.1 hv
  obtain ⟨s₀, v₀, hs₀, hv₀, -⟩ := ModuleSanity.exists_source_units
    (range (Subtype.val : U → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))ᶜ
  let v₁ := fun v => Units.map (AddMonoidAlgebra.mapRingHom _
    (PowerSeries.constantCoeff (R := ℂ))).toMonoidHom (v₀ v)
  have hv₁ : ∀ v, (v₁ v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1 := fun v => by
    simp [v₁, hv₀]
  obtain ⟨hs, hu, -⟩ := powerSeries (Manifold.sphereOrientation 2) s₀ v₀ v₁ hs₀ hv₀ hv₁
  have hinj := ClassicalLimitSanity.algebraMap_injective (Manifold.sphereOrientation 2) hS
    (by norm_num) x v₁ hv₁
  have h2 : ClassicalLimit.projection (Manifold.sphereOrientation 2) _ hs hu
      (SkeinModule.mk _ _ s₀ v₀ P) = 2 := by
    rw [map_mk, ClassicalLimitSanity.mk_punctureLoop _ _ v₁ ⟨v, hv⟩ hP, ClassicalLimit.mk_empty,
      Algebra.smul_def, mul_one, map_ofNat]
  refine ⟨_, s₀, v₀, v₁, hs, hu, P, hS.2.2.2, hs₀, h2, h2.trans_ne fun h => ?_,
    h2.trans_ne fun h => ?_⟩
  all_goals have hchar : CharZero (AddMonoidAlgebra ℂ
      (↥(range (Subtype.val : U → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))ᶜ →₀ ℤ)) :=
    charZero_of_injective_algebraMap (algebraMap ℂ _).injective
  · exact two_ne_zero (hinj ((map_ofNat _ 2).trans (h.trans (_root_.map_zero _).symm)))
  · exact OfNat.ofNat_ne_one 2 (hinj ((map_ofNat _ 2).trans (h.trans (_root_.map_one _).symm)))

end

end Skein.RogerYang.ProjectionSanity
