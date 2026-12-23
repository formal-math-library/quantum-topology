/-
Moves between surgery presentations of a 3-manifold.
-/
import Canon.Export.CGP.SurgeryData
import Canon.Kirby.FullTwist
import Canon.Manifold.CompactIsotopy

/-!
# Moves between surgery presentations of a 3-manifold

A surgery presentation of an oriented 3-manifold `M` is a framed link `L` in the 3-sphere with a
map `g` that identifies the exterior of `L` with a part of `M` and exhibits `M` as the result of
surgery on `L`.  An isotopy of `L` and a blow-down of a component carry the exterior of `L` to the
exterior of the new link, and so induce a diffeomorphism between the results of the two surgeries,
well-defined up to isotopy.  Two presentations of one manifold are related by a move when the
induced diffeomorphism is isotopic to the identity.

## Main definitions

* `Published2.KirbyMoves.IsBlowDownMap L L' τ`: the map `τ` carries the exterior of `L` to that of
  `L'` by the twist of a blow-down.
* `Published2.KirbyMoves.AgreeOutside I L g g'`: two maps of the exterior of `L` agree up to an
  isotopy of the manifold.
* `Published2.KirbyMoves.IsPresentedBlowDown o L g L' g'`,
  `Published2.KirbyMoves.IsPresentedIsotopy o L g L' g'`: two surgery presentations of `M` are
  related by a blow-down, by an isotopy.
* `Published2.KirbyMoves.IsPresentedMove o L g L' g'`: two surgery presentations of `M` are related
  by an isotopy, a blow-down or a blow-up.
-/

open scoped Manifold ContDiff

namespace Published2.KirbyMoves

variable {m n : ℕ}

/-- The map `τ` of the 3-sphere into itself carries the exterior of the framed link `L` to that of
the framed link `L'` **as a blow-down does**.  A component `K` of `L` has framing `ε = ±1`, and an
orientation-preserving diffeomorphism `ψ` of the sphere puts it on the great circle
`t ↦ (cos t, sin t, 0, 0)`, so that `K` is an unknot.  The map `τ` is `ψ` followed by `-ε` full
twists about this circle; it is a diffeomorphism away from `K`.  It carries the other components of
`L` to those of `L'`, and the framing of a component drops by `ε` times the square of its linking
number with `K`.

See more: costantino-geer-patureau-surgery-non-semisimple p.29
See more: habiro-unified-wrt p.35
Convention: any number of strands may run through a disc spanned by `K`; the values of `τ` on `K` play no role. -/
def IsBlowDownMap
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (τ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop :=
  ∃ (k : Fin m) (ι : Fin n ↪ Fin m)
    (ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    Set.range ι = {k}ᶜ ∧ (L.framing k = 1 ∨ L.framing k = -1) ∧
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) ψ ∧
    (∀ t : ℝ, (ψ (L.toLink k t) : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0]) ∧
    (∀ x, x ∉ Set.range (L.toLink k) →
      (τ x : EuclideanSpace ℝ (Fin 4)) = Kirby.fullTwist (-L.framing k) (ψ x)) ∧
    ∀ i : Fin n, (∀ t : ℝ, L'.toLink i t = τ (L.toLink (ι i) t)) ∧
      L'.framing i = L.framing (ι i) - L.framing k * L.toLink.sphereLinkingNumber (ι i) k ^ 2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- The maps `g` and `g'` from the 3-sphere to the manifold `M` **agree on the exterior of the link
`L` up to an isotopy of `M`**: outside a closed tubular neighbourhood of `L`, the map `g'` is `g`
followed by a diffeomorphism of `M` that is isotopic to the identity.

See more: costantino-geer-patureau-surgery-non-semisimple p.29
Convention: the values on the neighbourhood play no role; the isotopy has compact support, as it always has when `M` is closed. -/
def AgreeOutside (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (g g' : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) : Prop :=
  ∃ (T : Knot.Tube L) (φ : ℝ → M ≃ₘ⟮I, I⟯ M), Manifold.IsCompactlySupportedIsotopy I φ ∧
    ∀ x, x ∉ T.closedTube → φ 1 (g x) = g' x

variable [IsManifold I ∞ M]

/-- Two surgery presentations of the oriented 3-manifold `(M, o)` are **related by a blow-down**:
the maps `g` and `g'` exhibit `M` as the result of surgery on the framed links `L` and `L'`, and
`L'` arises from `L` by removing an unknot with framing `±1` and twisting the strands that run
through it, in such a way that the induced diffeomorphism of `M` is isotopic to the identity: if
`τ` is the map of the exteriors, then `g' ∘ τ` agrees with `g` up to an isotopy of `M`.

The change of the link is a Fenn–Rourke move, with any number of strands through the unknot, as on
the second page; the condition on the induced diffeomorphism is that of the first.

See more: costantino-geer-patureau-surgery-non-semisimple p.29
See more: habiro-unified-wrt p.35
Convention: surgery presentations of one manifold are compared through the identity of `M`; a diffeomorphism between two manifolds can be put into the map `g`. -/
def IsPresentedBlowDown (o : Manifold.Orientation I M)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
    (L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (g' : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) : Prop :=
  (∃ T, Export.IsSurgeryAlong L T o g) ∧ (∃ T', Export.IsSurgeryAlong L' T' o g') ∧
    ∃ τ, IsBlowDownMap L L' τ ∧ AgreeOutside I L.toLink g (g' ∘ τ)

/-- Two surgery presentations of the oriented 3-manifold `(M, o)` are **related by an isotopy**: the
maps `g` and `g'` exhibit `M` as the result of surgery on the framed links `L` and `L'`, and an
isotopy of the 3-sphere with end `α` moves `L` to `L'` in such a way that the induced diffeomorphism
of `M` is isotopic to the identity: `g' ∘ α` agrees with `g` up to an isotopy of `M`.

See more: costantino-geer-patureau-surgery-non-semisimple p.29
Convention: framed links carry no numbers and no orientations of their components, so the isotopy may permute and reverse them. -/
def IsPresentedIsotopy (o : Manifold.Orientation I M)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
    (L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (g' : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) : Prop :=
  (∃ T, Export.IsSurgeryAlong L T o g) ∧ (∃ T', Export.IsSurgeryAlong L' T' o g') ∧
    ∃ (α : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (e : Fin n ≃ Fin m) (ε : Fin n → Bool),
      Manifold.IsCompactlySupportedIsotopy (𝓡 3) α ∧
      (∀ i, (∀ t, L'.toLink.reorient ε i t = α 1 (L.toLink (e i) t)) ∧
        L'.framing i = L.framing (e i)) ∧
      AgreeOutside I L.toLink g (g' ∘ α 1)

/-- Two surgery presentations of the oriented 3-manifold `(M, o)` are **related by an elementary
move** whose induced diffeomorphism of `M` is isotopic to the identity: by an isotopy, by a
blow-down, which removes an unknot with framing `±1`, or by the inverse of one, a blow-up.

Blow-downs and their inverses are the Fenn–Rourke moves of the second page; the condition on the
induced diffeomorphism is that of the first.

See more: costantino-geer-patureau-surgery-non-semisimple p.29
See more: habiro-unified-wrt p.35
Convention: handle slides are composites of these moves and are no separate kind. -/
def IsPresentedMove (o : Manifold.Orientation I M)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
    (L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (g' : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) : Prop :=
  IsPresentedIsotopy o L g L' g' ∨ IsPresentedBlowDown o L g L' g' ∨ IsPresentedBlowDown o L' g' L g

end Published2.KirbyMoves
