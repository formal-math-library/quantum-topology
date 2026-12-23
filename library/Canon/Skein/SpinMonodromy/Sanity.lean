/-
Tests for the spin monodromy of a framed knot.
-/
import Canon.Skein.SpinMonodromy
import Canon.Lemmas.Skein.SpinMonodromyReparam
import Canon.Lemmas.Skein.ThickenedPlaneBandFrames
import Canon.Lemmas.Manifold.CircleSpinCount

/-!
# Tests for the spin monodromy of a framed knot

* the homomorphism of a spin structure `Skein.IsSpinMonodromy.SpinStructure` at a base frame is a
  spin structure `Manifold.SpinStructureB` at that frame; on a connected manifold it determines
  the spin structure, and every `Manifold.SpinStructureB` arises; the circle has exactly two
  spin structures;
* a framed knot has at most one monodromy with respect to a spin structure, and exactly one as
  soon as its band has a frame loop, on every surface, connected or not; the thickened surface of
  a knot with a monodromy has dimension three; a constant map, which is not a band, has no
  monodromy;
* the monodromy is read on any frame loop of the band and on any element of the fundamental
  group, at any base frame, representing it: the third vectors of the frames, which the
  definition leaves free, do not matter, and neither does the base frame;
* it is also read on rescaled frames, such as the oriented orthonormal frames of a Riemannian
  metric whose first vector is the unit tangent vector of the knot and whose second vector is the
  normalised part of the framing vector orthogonal to the knot;
* the monodromy does not depend on the parametrisation of the knot: a reparametrisation by a
  map of the line with positive derivative that commutes with the translation by `1` does not
  change it, in particular a change of the point where the knot starts, and neither does running
  the knot in the other direction;
* it depends on the framing: one more full twist of the framing changes it;
* on a connected surface the monodromy is read on all the elements, at a given base frame,
  representing a frame loop, and twisting the spin structure by a class of `H¹(F × ℝ; ℤ/2)` adds
  the value of the class on the knot to the monodromy;
* the thickened Euclidean plane has a spin structure, and every framed knot of the thickened
  plane has exactly one monodromy with respect to every spin structure;
* with respect to every spin structure of the thickened plane, the round circle of the plane
  with its vertical framing, the trivial knot with the framing of a disc that it bounds, has
  monodromy `1` and not `0`;
* the lifted figure-eight curve with its vertical framing, an unknot whose diagram has one
  crossing, has monodromy `0` and not `1`.
-/

namespace Skein

namespace IsSpinMonodromy

namespace SpinStructure

open scoped Manifold
open Module Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Orientation I M}

/-- The homomorphism of a spin structure at a base frame `p₀` is a spin class: with it, the spin
structure gives a spin structure in the form `Manifold.SpinStructureB` at `p₀`. -/
theorem isSpinClass_val (σ : SpinStructure o) (p₀ : OrientedFrameBundle o) :
    IsSpinClass (σ.1 p₀) :=
  σ.2.2 p₀

/-- **On a connected manifold a spin structure is determined by its homomorphism at one base
frame.** -/
theorem eq_of_val_eq [ConnectedSpace M] {σ σ' : SpinStructure o}
    {p₀ : OrientedFrameBundle o} (h : σ.1 p₀ = σ'.1 p₀) : σ = σ' :=
  (bijective_restrict p₀).1 (Subtype.ext h)

/-- **On a connected manifold the spin structures are those of `Manifold.SpinStructureB`.**
Every spin structure `τ` in the form `Manifold.SpinStructureB` at a base frame `p₀` is the
homomorphism at `p₀` of a spin structure: a spin class at `p₀` extends to all base frames.  With
`eq_of_val_eq`, taking the homomorphism at `p₀` is a bijection from
`Skein.IsSpinMonodromy.SpinStructure o` onto `Manifold.SpinStructureB o p₀`. -/
theorem exists_val_eq [ConnectedSpace M] {p₀ : OrientedFrameBundle o}
    (τ : SpinStructureB o p₀) : ∃ σ : SpinStructure o, σ.1 p₀ = τ.1 := by
  obtain ⟨σ, hσ⟩ := (bijective_restrict p₀).2 τ
  exact ⟨σ, congrArg Subtype.val hσ⟩

/-- The homomorphisms of a spin structure at two base frames take the same value on elements
that represent the same free loop of frames. -/
theorem val_eq_of_representsLoop (σ : SpinStructure o) {p q : OrientedFrameBundle o}
    {g : FundamentalGroup (OrientedFrameBundle o) p}
    {g' : FundamentalGroup (OrientedFrameBundle o) q} {ℓ : C(Circle, OrientedFrameBundle o)}
    (hg : FundamentalGroup.RepresentsLoop g ℓ) (hg' : FundamentalGroup.RepresentsLoop g' ℓ) :
    σ.1 p g = σ.1 q g' :=
  σ.apply_eq_of_representsLoop hg hg'

/-- **The circle has exactly two spin structures.**  In dimension one there is no rotation
loop, and the spin structures of the circle are the two mod 2 classes of its frame bundle. -/
theorem natCard_circle : Nat.card (SpinStructure (sphereOrientation 1)) = 2 := by
  have := connectedSpace_sphere 1
  rw [Nat.card_congr (Equiv.ofBijective _ (bijective_restrict (circleTangentLoop 1)))]
  exact SpinStructureB.natCard_circle _

end SpinStructure

open scoped Manifold ContDiff
open Module Manifold FundamentalGroup

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : Manifold.Orientation I F} {σ : SpinStructure (thickenedOrientation o)}
  {b : ℝ × ℝ → F × ℝ} {s s' : ZMod 2}

/-- The closed curve `φ` of positively oriented frames of `F × ℝ` is a **frame loop** of the band
`b`: for every real `t`, the frame `φ (exp (2πit))` has the velocity `∂b/∂t (t, 0)` of the knot
as first vector and the framing vector `∂b/∂u (t, 0)` as second vector, both tangent vectors at
the point `b (t, 0)`.  It is the condition on the frames in `Skein.IsSpinMonodromy`; the third
vector of the frames is free. -/
def IsFrameLoop (o : Manifold.Orientation I F) (h : 3 = finrank ℝ (E × ℝ)) (b : ℝ × ℝ → F × ℝ)
    (φ : C(Circle, OrientedFrameBundle (thickenedOrientation o))) : Prop :=
  ∀ t : ℝ,
    (φ (Circle.exp (2 * Real.pi * t))).1.2 (Fin.cast h 0) =
        ⟨b (t, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b (t, 0) (1, 0)⟩ ∧
      (φ (Circle.exp (2 * Real.pi * t))).1.2 (Fin.cast h 1) =
        ⟨b (t, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b (t, 0) (0, 1)⟩

/-- A framed knot has at most one monodromy with respect to a spin structure. -/
theorem eq_of_isSpinMonodromy (hs : IsSpinMonodromy σ b s) (hs' : IsSpinMonodromy σ b s') :
    s = s' :=
  hs.unique hs'

/-- Only knots of thickened surfaces have a monodromy: the model space of `F` has dimension
two. -/
theorem finrank_eq_two (hs : IsSpinMonodromy σ b s) : finrank ℝ E = 2 := by
  obtain ⟨-, h, -⟩ := hs
  rw [finrank_prod, finrank_self] at h
  omega

/-- A constant map is not a band, and has no monodromy. -/
theorem not_isSpinMonodromy_const (x : F × ℝ) : ¬ IsSpinMonodromy σ (fun _ => x) s := by
  rintro ⟨hb, -⟩
  have h := (hb.2.2.2.1 0 0 0 0 0 1 (by simp) (by simp) rfl).2.1
  exact zero_ne_one h

/-- **Every framed knot with a frame loop has exactly one monodromy**, on every oriented
surface, connected or not, and whichever component of the thickened surface carries the knot:
if `φ` is a frame loop of the band, whose frames have the velocity of the knot as first vector
and the framing vector as second vector, there is exactly one `s` that is the monodromy of the
band. -/
theorem existsUnique_of_frames
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => b)) (h : 3 = finrank ℝ (E × ℝ))
    (φ : C(Circle, OrientedFrameBundle (thickenedOrientation o)))
    (hφ : IsFrameLoop o h b φ) :
    ∃! s : ZMod 2, IsSpinMonodromy σ b s :=
  existsUnique_isSpinMonodromy hb hφ

/-- The monodromy is read on any frame loop of the band and on any element of the fundamental
group, at any base frame `p₀`, that represents it: if `φ` is a frame loop of the band and `g`
represents `φ`, then `s` is the monodromy exactly when the homomorphism of the spin structure at
`p₀` is `(-1) ^ s` on `g`, whatever the third vectors of the frames are. -/
theorem iff_apply_of_frames
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => b)) (h : 3 = finrank ℝ (E × ℝ))
    (φ : C(Circle, OrientedFrameBundle (thickenedOrientation o)))
    (hφ : IsFrameLoop o h b φ)
    {p₀ : OrientedFrameBundle (thickenedOrientation o)}
    {g : FundamentalGroup (OrientedFrameBundle (thickenedOrientation o)) p₀}
    (hg : RepresentsLoop g φ) : IsSpinMonodromy σ b s ↔ σ.1 p₀ g = (-1) ^ s.val :=
  isSpinMonodromy_iff_of_representsLoop hb hφ hg

/-- **The monodromy is read on the orthonormal frames of a metric.**  Let `φ` be a frame loop of
the band, with frames `(e₁, e₂, e₃)`, and let `φ'` be a closed curve of positively oriented
frames whose first vector is a positive multiple of `e₁` and whose second vector is a positive
multiple of `e₂` plus a multiple of `e₁`, at every point of the circle; the third vectors are
arbitrary.  The oriented orthonormal frames of a Riemannian metric with first vector `e₁ / |e₁|`
and second vector the normalised part of `e₂` orthogonal to `e₁` are of this kind.  If `g`
represents `φ'`, at any base frame `p₀`, then `s` is the monodromy exactly when the homomorphism
of the spin structure at `p₀` is `(-1) ^ s` on `g`. -/
theorem iff_apply_of_rescaled_frames
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => b)) (h : 3 = finrank ℝ (E × ℝ))
    (φ φ' : C(Circle, OrientedFrameBundle (thickenedOrientation o)))
    (hφ : IsFrameLoop o h b φ)
    (h0 : ∀ z : Circle, ∃ α : ℝ, 0 < α ∧ (φ' z).1.2 (Fin.cast h 0) =
      ⟨(φ z).1.1, α • OrientedFrameBundle.vec (φ z) (Fin.cast h 0)⟩)
    (h1 : ∀ z : Circle, ∃ γ δ : ℝ, 0 < γ ∧ (φ' z).1.2 (Fin.cast h 1) =
      ⟨(φ z).1.1, γ • OrientedFrameBundle.vec (φ z) (Fin.cast h 1) +
        δ • OrientedFrameBundle.vec (φ z) (Fin.cast h 0)⟩)
    {p₀ : OrientedFrameBundle (thickenedOrientation o)}
    {g : FundamentalGroup (OrientedFrameBundle (thickenedOrientation o)) p₀}
    (hg : RepresentsLoop g φ') : IsSpinMonodromy σ b s ↔ σ.1 p₀ g = (-1) ^ s.val :=
  isSpinMonodromy_iff_of_rescaled hb hφ h0 h1 hg

/-- **The monodromy does not depend on the starting point of the parametrisation**: the band
`(t, u) ↦ b (t + c, u)` has the monodromy of `b`. -/
theorem of_shift (c : ℝ) (hs : IsSpinMonodromy σ b s) :
    IsSpinMonodromy σ (fun p : ℝ × ℝ => b (p.1 + c, p.2)) s :=
  hs.shift c

/-- **The monodromy does not depend on the direction of the parametrisation**: the band
`(t, u) ↦ b (-t, u)`, the same framed knot run in the other direction, has the monodromy of
`b`. -/
theorem of_reverse (hs : IsSpinMonodromy σ b s) :
    IsSpinMonodromy σ (fun p : ℝ × ℝ => b (-p.1, p.2)) s :=
  hs.reverse

/-- **The monodromy does not depend on the parametrisation of the knot.**  Let `ρ` be a smooth
map of the line with positive derivative that commutes with the translation by `1`, so that
`(t, u) ↦ b (ρ t, u)` is the band `b` with its knot reparametrised.  If `s` is the monodromy of
`b` and `s'` is the monodromy of the reparametrised band, then `s = s'`. -/
theorem eq_of_reparam {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hper : ∀ x, ρ (x + 1) = ρ x + 1)
    (hder : ∀ x, 0 < deriv ρ x) (hs : IsSpinMonodromy σ b s)
    (hs' : IsSpinMonodromy σ (fun p : ℝ × ℝ => b (ρ p.1, p.2)) s') : s = s' := by
  obtain ⟨-, h, φ', hφ', -⟩ := id hs'
  exact (hs.reparam hρ hper hder hφ').unique hs'

/-- The reparametrised band has the monodromy of `b` as soon as it has a frame loop: if `s` is
the monodromy of `b` and `φ'` is a frame loop of the band `(t, u) ↦ b (ρ t, u)`, with `ρ` as in
`eq_of_reparam`, then `s` is the monodromy of this band. -/
theorem of_reparam {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hper : ∀ x, ρ (x + 1) = ρ x + 1)
    (hder : ∀ x, 0 < deriv ρ x) (hs : IsSpinMonodromy σ b s) (h : 3 = finrank ℝ (E × ℝ))
    (φ' : C(Circle, OrientedFrameBundle (thickenedOrientation o)))
    (hφ' : IsFrameLoop o h (fun p : ℝ × ℝ => b (ρ p.1, p.2)) φ') :
    IsSpinMonodromy σ (fun p : ℝ × ℝ => b (ρ p.1, p.2)) s :=
  hs.reparam hρ hper hder hφ'

/-- **The monodromy depends on the framing.**  Let `φ` be a frame loop of the band `b`, with
frames `(e₁, e₂, e₃)`, and let `b'` be a band with the core and the velocity of `b` whose framing
vector at the parameter `t` is `cos (2πt) e₂ + sin (2πt) e₃`, the framing of `b` turned once
around the knot.  If `s` is the monodromy of `b`, then `s + 1` is the monodromy of `b'`. -/
theorem twist_framing (hs : IsSpinMonodromy σ b s) {b' : ℝ × ℝ → F × ℝ}
    (hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => b'))
    (h : 3 = finrank ℝ (E × ℝ)) (φ : C(Circle, OrientedFrameBundle (thickenedOrientation o)))
    (hφ : IsFrameLoop o h b φ)
    (h0 : ∀ t : ℝ, (⟨b' (t, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b' (t, 0) (1, 0)⟩ :
      TangentBundle (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) =
        ⟨b (t, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b (t, 0) (1, 0)⟩)
    (h1 : ∀ t : ℝ, (⟨b' (t, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b' (t, 0) (0, 1)⟩ :
      TangentBundle (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) =
        ⟨(φ (Circle.exp (2 * Real.pi * t))).1.1,
          Real.cos (2 * Real.pi * t) •
              OrientedFrameBundle.vec (φ (Circle.exp (2 * Real.pi * t))) (Fin.cast h 1) +
            Real.sin (2 * Real.pi * t) •
              OrientedFrameBundle.vec (φ (Circle.exp (2 * Real.pi * t))) (Fin.cast h 2)⟩) :
    IsSpinMonodromy σ b' (s + 1) :=
  hs.twistFraming hb' hφ h0 h1

end General

section Connected

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [ConnectedSpace F]
  {o : Manifold.Orientation I F} {σ σ' : SpinStructure (thickenedOrientation o)}
  {p₀ : OrientedFrameBundle (thickenedOrientation o)} {b : ℝ × ℝ → F × ℝ} {s : ZMod 2}

/-- On a connected surface every frame loop is represented in the fundamental group at every
base frame `p₀`, and `s` is the monodromy exactly when the homomorphism of the spin structure at
`p₀` is `(-1) ^ s` on all the elements that represent a frame loop of the band. -/
theorem iff_forall_of_frames
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => b)) (h : 3 = finrank ℝ (E × ℝ))
    (φ : C(Circle, OrientedFrameBundle (thickenedOrientation o)))
    (hφ : IsFrameLoop o h b φ) :
    IsSpinMonodromy σ b s ↔
      ∀ g : FundamentalGroup (OrientedFrameBundle (thickenedOrientation o)) p₀,
        RepresentsLoop g φ → σ.1 p₀ g = (-1) ^ s.val :=
  isSpinMonodromy_iff_forall hb hφ p₀

/-- Twisting the spin structure by a class `α` of `H¹(F × ℝ; ℤ/2)` adds to the monodromy of a
framed knot the value of `α` on the knot: if the homomorphism of `σ'` at the base frame `p₀` is
that of `σ` twisted by `α`, that is `g ↦ σ g * α (π g)` with `π` induced by the projection of
the frame bundle, as in `Manifold.SpinStructureB.twist`, and `α` is `(-1) ^ e` on the elements
representing the core `c` of the band, the monodromy `s` with respect to `σ` becomes `s + e`
with respect to `σ'`. -/
theorem twist_add (α : FundamentalGroup (F × ℝ) (OrientedFrameBundle.proj p₀) →* ℤˣ)
    (hσ' : ∀ g : FundamentalGroup (OrientedFrameBundle (thickenedOrientation o)) p₀,
      σ'.1 p₀ g = σ.1 p₀ g * α (FundamentalGroup.map OrientedFrameBundle.proj p₀ g))
    {c : C(Circle, F × ℝ)} (hc : ∀ t : ℝ, c (Circle.exp (2 * Real.pi * t)) = b (t, 0))
    {e : ZMod 2}
    (hα : ∀ k : FundamentalGroup (F × ℝ) (OrientedFrameBundle.proj p₀),
      RepresentsLoop k c → α k = (-1) ^ e.val)
    (hs : IsSpinMonodromy σ b s) : IsSpinMonodromy σ' b (s + e) :=
  hs.twist α hσ' hc hα

end Connected

section Plane

/-- The thickened Euclidean plane has a spin structure. -/
theorem nonempty_spinStructure_plane :
    Nonempty (SpinStructure (thickenedOrientation (Manifold.Orientation.euclidean 2))) :=
  ThickenedPlane.nonempty_isSpinMonodromy_spinStructure

/-- **The trivial knot has monodromy `1`.**  The round circle of the plane with its vertical
framing, which is the framing of the flat disc that it bounds, has monodromy `1` with respect to
every spin structure of the thickened plane: the lift of its frame loop does not close up. -/
theorem circle_one
    (σ : SpinStructure (thickenedOrientation (Manifold.Orientation.euclidean 2))) :
    IsSpinMonodromy σ (verticalBand planeCircleTurn (fun _ => 0) 1) 1 :=
  ThickenedPlane.isSpinMonodromy_circle σ

/-- The round circle with its vertical framing does not have monodromy `0`. -/
theorem circle_not_zero
    (σ : SpinStructure (thickenedOrientation (Manifold.Orientation.euclidean 2))) :
    ¬ IsSpinMonodromy σ (verticalBand planeCircleTurn (fun _ => 0) 1) 0 := fun h =>
  absurd (h.unique (ThickenedPlane.isSpinMonodromy_circle σ)) (by decide)

/-- **An unknot with one crossing has monodromy `0`.**  The lifted figure-eight curve
`t ↦ (sin 2πt, sin 4πt)` at the heights `cos 2πt`, with its vertical framing, has monodromy `0`
with respect to every spin structure of the thickened plane: its frame loop can be contracted,
so its lift closes up.  It is the trivial knot with a framing that makes one full twist. -/
theorem eight_zero
    (σ : SpinStructure (thickenedOrientation (Manifold.Orientation.euclidean 2))) :
    IsSpinMonodromy σ (verticalBand ThickenedPlane.eightCurve FigureEight.height (1 / 2)) 0 :=
  ThickenedPlane.isSpinMonodromy_eight σ

/-- The lifted figure-eight curve with its vertical framing does not have monodromy `1`. -/
theorem eight_not_one
    (σ : SpinStructure (thickenedOrientation (Manifold.Orientation.euclidean 2))) :
    ¬ IsSpinMonodromy σ (verticalBand ThickenedPlane.eightCurve FigureEight.height (1 / 2)) 1 :=
  fun h => absurd (h.unique (ThickenedPlane.isSpinMonodromy_eight σ)) (by decide)

/-- **A spin structure with these values exists.**  There is a spin structure of the thickened
plane with respect to which the round circle with its vertical framing has monodromy `1` and the
lifted figure-eight curve with its vertical framing has monodromy `0`. -/
theorem exists_circle_one_eight_zero :
    ∃ σ : SpinStructure (thickenedOrientation (Manifold.Orientation.euclidean 2)),
      IsSpinMonodromy σ (verticalBand planeCircleTurn (fun _ => 0) 1) 1 ∧
        IsSpinMonodromy σ (verticalBand ThickenedPlane.eightCurve FigureEight.height (1 / 2))
          0 :=
  let ⟨σ⟩ := nonempty_spinStructure_plane
  ⟨σ, circle_one σ, eight_zero σ⟩

/-- **Every framed knot of the thickened plane has a monodromy.**  For every band of the
thickened Euclidean plane and every spin structure there is exactly one monodromy: the velocity
of the knot, the framing vector and their vector product form a closed curve of positively
oriented frames along the knot, and the spin structure is `1` or `-1` on its class. -/
theorem existsUnique_plane
    (σ : SpinStructure (thickenedOrientation (Manifold.Orientation.euclidean 2)))
    {b : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    (hb : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => b)) :
    ∃! s : ZMod 2, IsSpinMonodromy σ b s := by
  obtain ⟨φ, hφ⟩ := ThickenedPlane.exists_isBandFrameLoop hb
  exact existsUnique_isSpinMonodromy hb hφ

/-- **On the thickened plane the monodromy does not depend on the parametrisation of the
knot**: for `ρ` a smooth map of the line with positive derivative that commutes with the
translation by `1`, the band `(t, u) ↦ b (ρ t, u)` has the monodromy of `b`. -/
theorem of_reparam_plane
    (σ : SpinStructure (thickenedOrientation (Manifold.Orientation.euclidean 2)))
    {b : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ} {s : ZMod 2} {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hper : ∀ x, ρ (x + 1) = ρ x + 1) (hder : ∀ x, 0 < deriv ρ x)
    (hs : IsSpinMonodromy σ b s) : IsSpinMonodromy σ (fun p : ℝ × ℝ => b (ρ p.1, p.2)) s := by
  obtain ⟨φ', hφ'⟩ := ThickenedPlane.exists_isBandFrameLoop
    (hs.1.comp_lengthwise (ρ := fun _ => ρ) (fun _ => hρ) (fun _ => hper) (fun _ => hder))
  exact hs.reparam hρ hper hder hφ'

end Plane

end IsSpinMonodromy

end Skein
