import Canon.Lemmas.Lasagna.SphereSquare.Handlebody.ModelTube
import Canon.Lemmas.Links3.Manifold3.DrillingEmbedding
import Canon.Lemmas.Links3.Manifold3.GreatCircleComplement
import Canon.Lemmas.Links3.Manifold3.SolidToriLink
import Canon.Lemmas.Links3.Manifold3.ThickTorus
import Canon.Lemmas.Links3.Manifold3.ThickenedTorusKnot
import Canon.Published3.Manifold3.Drilling
import Canon.Published3.Manifold3.FramedLink
import Canon.WRT.LinkTrace

/-!
# Tests for `Canon.Published3.Manifold3.FramedLink`

* Framed links are the finite families of disjoint embedded solid tori, and the link consists of the
  cores of these solid tori.
* A great circle in the 3-sphere has one framing for every integer, the linking number with its
  parallel.  The Hopf link is a framed link in the 3-sphere.  A component of a framed link, such as
  this one, is a framed knot in the complement of another component, which has an end there.
* A framed knot may run along an end.  No framed link runs twice through one knot.
-/

namespace Published3.FramedLinkSanity

open Set
open scoped Manifold ContDiff

universe u v

variable {ι : Type v} (M : TorusEndedManifold.{u} ι) {n : ℕ}

/-- Framed links are the same as finite families of disjoint embedded solid tori `S¹ × ℂ`. -/
theorem exists_framedLink_iff (f : Fin n → Circle × ℂ → M.carrier) :
    (∃ F : M.FramedLink n, ∀ i a w, F.tube i (a, w) = f i (Circle.exp a, w)) ↔
      (∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (f i)) ∧
      ∀ i j p q, f i p = f j q → i = j ∧ p = q := by
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨fun i => F.tube.isLocalDiffeomorph_of_apply_exp fun a w => (hF i a w).symm, ?_⟩
    rintro i j ⟨x, w⟩ ⟨y, w'⟩ h
    obtain ⟨a, rfl⟩ := Circle.exp_surjective x
    obtain ⟨b, rfl⟩ := Circle.exp_surjective y
    rw [← hF, ← hF] at h
    obtain ⟨hij, rfl, k, hk⟩ := F.tube.injective h
    exact ⟨hij, Prod.ext (Circle.exp_eq_exp.2 ⟨k, by linarith⟩) rfl⟩
  · rintro ⟨hf, hinj⟩
    exact ⟨⟨_, Knot.Tube.ofSolidTori hf hinj⟩, fun _ _ _ => rfl⟩

variable {M}

/-- The link of a framed link is the union of the cores of its solid tori. -/
theorem carrier_link (F : M.FramedLink n) :
    F.link.carrier = ⋃ i, F.tube i '' {p | p.2 = 0} := by
  ext x
  simp only [Knot.Link.carrier, mem_iUnion, mem_range, mem_image, mem_ofPred_eq, Prod.exists]
  exact exists_congr fun i => ⟨fun ⟨a, h⟩ => ⟨a, 0, rfl, (F.tube.core i a).trans h⟩,
    fun ⟨a, w, hw, h⟩ => ⟨a, by rw [← F.tube.core, ← h, hw]⟩⟩

/-- The components of a framed link are disjoint. -/
theorem range_link_ne (F : M.FramedLink n) {i j : Fin n} (h : i ≠ j) :
    range (F.link i) ≠ range (F.link j) := fun h' => by
  obtain ⟨t, ht⟩ := h'.le ⟨0, rfl⟩
  exact h (F.link.injective ht).1.symm

/-- The 3-sphere with its orientation. -/
noncomputable def sphereThree : Manifold.OrientedManifold.{0} (𝓡 3) where
  carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  orientation := Manifold.sphereOrientation 3

instance : CompactSpace sphereThree.carrier :=
  inferInstanceAs (CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))

/-- A great circle in the 3-sphere has a framing for every integer: its parallel winds this many
times around it. -/
theorem exists_framedLink_greatCircle (k : ℤ) :
    ∃ F : (TorusEndedManifold.ofClosed sphereThree).FramedLink 1,
      F.link = Knot.SphereTube.greatCircle ∧
        Knot.Link.sphereLinkingNumber (F.tube.corePair 0) 0 1 = k :=
  ⟨⟨_, Knot.SphereTube.tube k⟩, rfl, Knot.SphereTube.sphereLinkingNumber_corePair_tube k⟩

open Lasagna.SphereSquare.Handlebody in
/-- The Hopf link of two great circles of the 3-sphere `|z|² + |w|² = 1` is a framed link: its solid
tori are the parts `|w| < |z|` and `|z| < |w|` of the sphere. Its components have the linking number
one, and its parallels are not linked with the components. -/
theorem exists_framedLink_hopf :
    ∃ F : (TorusEndedManifold.ofClosed sphereThree).FramedLink 2,
      Knot.Link.sphereLinkingNumber F.link 0 1 = 1 ∧
        ∀ i, Knot.Link.sphereLinkingNumber (F.tube.corePair i) 0 1 = 0 :=
  ⟨⟨Kirby.complexHopf, modelTube⟩, Kirby.sphereLinkingNumber_complexHopf,
    sphereLinkingNumber_modelTube⟩

/-- A component of a framed link is a framed knot in the complement of another one. -/
theorem exists_framedLink_drill (F : M.FramedLink 2) :
    ∃ (F₀ : M.FramedLink 1) (G : F₀.drill.FramedLink 1), (∀ t, F₀.link 0 t = F.link 0 t) ∧
      ∀ t, (G.link 0 t : F₀.link.complement).1 = F.link 1 t := by
  let F₀ : M.FramedLink 1 := ⟨_, F.tube.sublink (Fin.castAddEmb (n := 1) 1)⟩
  have hne (i : Fin 1) (p q : ℝ × ℂ) : F₀.tube i p ≠ F.tube 1 q := fun h => by
    obtain rfl := Subsingleton.elim i 0
    exact absurd (F.tube.injective (i := 0) (s := p.1) (w := p.2) (t := q.1) (w' := q.2) h).1
      (by decide)
  have hf (a : ℝ) (w : ℂ) : F.tube 1 (Complex.arg (Circle.exp a), w) = F.tube 1 (a, w) :=
    F.tube.apply_arg_exp 1 a w
  let f (_ : Fin 1) (q : Circle × ℂ) : F₀.drill.carrier :=
    ⟨F.tube 1 (Complex.arg q.1, q.2), (F₀.link.mem_complement _).2 fun i a h =>
      hne i _ _ ((F₀.tube.core i a).trans h)⟩
  have h : ∃ G : F₀.drill.FramedLink 1, ∀ i a w, G.tube i (a, w) = f i (Circle.exp a, w) := by
    refine (exists_framedLink_iff F₀.drill f).2 ⟨fun i q =>
      Manifold.isLocalDiffeomorphAt_of_comp_left (j := F₀.incl) Subtype.val_injective
        (F₀.isLocalDiffeomorph_incl _)
        (F.tube.isLocalDiffeomorph_of_apply_exp (i := 1) hf q), ?_⟩
    rintro i j ⟨x, w⟩ ⟨y, w'⟩ h
    obtain ⟨a, rfl⟩ := Circle.exp_surjective x
    obtain ⟨b, rfl⟩ := Circle.exp_surjective y
    obtain ⟨-, rfl, k, hk⟩ :=
      F.tube.injective (((hf a w).symm.trans (congrArg Subtype.val h)).trans (hf b w'))
    exact ⟨Subsingleton.elim i j, Prod.ext (Circle.exp_eq_exp.2 ⟨k, by linarith⟩) rfl⟩
  obtain ⟨G, hG⟩ := h
  refine ⟨F₀, G, fun t => rfl, fun t => ?_⟩
  rw [← G.tube.core, hG]
  exact (hf t 0).trans (F.tube.core 1 t)

/-- A framed knot may run along an end, at any height: it need not avoid the ends. -/
theorem exists_framedLink_torusEnd (h : ℝ) : ∃ F : greatCircleComplement.FramedLink 1,
    ∀ t, F.link 0 t = greatCircleComplement.torusEnd () ((Circle.exp t, 1), h) := by
  have h1 : IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      ∞ (ThickTorus.level (· + h)) :=
    ThickTorus.isLocalDiffeomorph_level (by fun_prop) (fun t => (hasDerivAt_id t).add_const h)
      fun _ => one_ne_zero
  obtain ⟨F, hF⟩ := (exists_framedLink_iff greatCircleComplement fun (_ : Fin 1) q =>
    greatCircleComplement.torusEnd () (ThickTorus.level (· + h) (thickenedTorusKnot q))).2
      ⟨fun _ q => ((isLocalDiffeomorph_thickenedTorusKnot q).comp _ _ (h1 _)).comp _ _
        (greatCircleComplement.isLocalDiffeomorph_torusEnd () _), fun i j p q hpq => by
      obtain ⟨h2, h3⟩ := Prod.ext_iff.1 (greatCircleComplement.injective_torusEnd _ _ _ _ hpq).2
      exact ⟨Subsingleton.elim i j,
        thickenedTorusKnot_injective (Prod.ext h2 (add_right_cancel h3))⟩⟩
  refine ⟨F, fun t => (F.tube.core 0 t).symm.trans ((hF 0 t 0).trans ?_)⟩
  simp [thickenedTorusKnot, ThickTorus.level]

end Published3.FramedLinkSanity
