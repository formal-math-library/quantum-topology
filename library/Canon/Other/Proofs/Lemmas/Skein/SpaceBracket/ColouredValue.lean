import Canon.Other.Proofs.Lemmas.Knot.CodeValue.SmoothingRealisation
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.ColouredStep
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Framing

/-!
# Values of coloured links in space read from coloured codes

The components of framed links in space carry colours, one colour `k₀` being that of the
unoriented components. A value of such links is read from coloured codes when it is unchanged by
coloured steps, is multiplied by `t` for each framing of a component of colour `k₀`, is that of
the coloured code for vertical links, and on codes satisfies the skein relation with the
coefficients `a`, `a'` and `d` for crossings and circles of colour `k₀`.
-/

noncomputable section

open Function
open scoped Manifold

namespace Canon.Skein.SpaceBracket

open FrameParity WritheForm

variable {κ : Type} {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]

open scoped Classical in
/-- The total change of the framing numbers of the components of colour `k₀` between two framings
of one family of curves. -/
def colourShift (k₀ : κ) {n : ℕ} {b b' : Fin n → ℝ → TangentBundle (𝓡 3) E3}
    (hb : IsFramedLinkBand b) (hb' : IsFramedLinkBand b') (f : Fin n → κ) : ℤ :=
  ∑ i with f i = k₀, ((toSpatial ⟨n, b, hb⟩).linkingMatrix i i -
    (toSpatial ⟨n, b', hb'⟩).linkingMatrix i i)

/-- The value `G` of coloured framed links in space is read by `g` from coloured codes, with curl
factor `t` and skein coefficients `a`, `a'` and `d` at the colour `k₀`. -/
structure IsDiagrammaticValue (k₀ : κ)
    (G : (L : FramedLink (𝓡 3) E3) → (Fin L.numComponents → κ) → W)
    (g : (D : LinkDiagram) → D.Colouring κ → W) (t : Rˣ) (a a' d : R) : Prop where
  step : ∀ {L L' : FramedLink (𝓡 3) E3} {f : Fin L.numComponents → κ}
    {f' : Fin L'.numComponents → κ}, L.IsColouredStep k₀ f L' f' → G L f = G L' f'
  frame : ∀ {n : ℕ} {b b' : Fin n → ℝ → TangentBundle (𝓡 3) E3} (hb : IsFramedLinkBand b)
    (hb' : IsFramedLinkBand b'), (∀ i u, (b' i u).proj = (b i u).proj) → ∀ f : Fin n → κ,
    G ⟨n, b, hb⟩ f = ((t ^ colourShift k₀ hb hb' f : Rˣ) : R) • G ⟨n, b', hb'⟩ f
  code : ∀ {D : LinkDiagram} [inst : D.Colouring κ] {M : Link}
    (h : ∀ i u, deriv (M.shadow i) u ≠ 0) {c : ℝ} (hc : c ≠ 0) {f : Fin M.numComponents → κ},
    D.IsColouredProjection M f → G (verticalLink M h hc) f = g D inst
  skein : ∀ {D : LinkDiagram} [inst : D.Colouring κ] (c : Fin D.numCrossings), D.IsPlanar →
    (∀ s, D.colour (c, s) = k₀) → ∀ {EA : LinkDiagram} [instA : EA.Colouring κ]
      {EB : LinkDiagram} [instB : EB.Colouring κ] {eA : {x // x ≠ c} ≃ Fin EA.numCrossings}
      {rA : Fin D.numCrossings × Bool → Bool} {eB : {x // x ≠ c} ≃ Fin EB.numCrossings}
      {rB : Fin D.numCrossings × Bool → Bool},
      LinkDiagram.IsBypassCode D EA k₀ c false eA rA →
      LinkDiagram.IsBypassCode D EB k₀ c true eB rB →
        g D inst = a • g EA instA + a' • g EB instB
  circle : ∀ {D : LinkDiagram} [inst : D.Colouring κ] [inst' : D.addCircle.Colouring κ],
    D.IsPlanar → (∀ x, D.addCircle.colour x = D.colour x) →
    D.addCircle.circleColours = k₀ ::ₘ D.circleColours → g D.addCircle inst' = d • g D inst

/-- A link whose points of other colours than `k₀` are left in place keeps the components of
those colours. -/
lemma keepsColours_of_curve_eq {L N : Link} {χ : E3 → κ} {k₀ : κ} (hL : L.IsColouredBy χ)
    (e : Fin L.numComponents ≃ Fin N.numComponents)
    (h : ∀ i u, χ (N.curve (e i) u) = χ (L.curve i u) ∧
      (χ (L.curve i u) ≠ k₀ → N.curve (e i) u = L.curve i u)) :
    N.IsColouredBy χ ∧ L.KeepsColours N χ k₀ := by
  refine ⟨fun j u => ?_, fun i hi => ⟨e i, CircleReparam.id, fun u => (h i u).2 ?_⟩⟩
  · obtain ⟨i, rfl⟩ := e.surjective j
    rw [(h i u).1, (h i 0).1, hL]
  · rwa [hL i u]

/-- Vertical links over one set of points differ by a coloured step when the points carry the
colours and the components of other colours than `k₀` run forwards along each other. -/
lemma isColouredStep_verticalLink_of_image_eq {L L' : Link} {χ : E3 → κ} {k₀ : κ}
    (hL : L.IsColouredBy χ) (hL' : L'.IsColouredBy χ) (hk : L.KeepsColours L' χ k₀)
    {h : ∀ i u, deriv (L.shadow i) u ≠ 0} {h' : ∀ i u, deriv (L'.shadow i) u ≠ 0} {c : ℝ}
    {hc : c ≠ 0} (e : (verticalLink L h hc).image = (verticalLink L' h' hc).image) :
    (verticalLink L h hc).IsColouredStep k₀ (fun i => χ (L.curve i 0)) (verticalLink L' h' hc)
      fun i => χ (L'.curve i 0) := by
  refine FramedLink.isColouredStep_of_support_eq ?_ (fun i j s u e' => ?_) fun i hi => ?_
  · rw [support_verticalLink, support_verticalLink, ← image_verticalLink (h := h) (hc := hc),
      ← image_verticalLink (h := h') (hc := hc), e]
  · show χ (L.curve i 0) = χ (L'.curve j 0)
    rw [← hL i s, ← hL' j u]
    exact congrArg χ e'
  · obtain ⟨j, q, hq⟩ := hk i hi
    exact ⟨j, q.toFun, q.smooth.continuous, by simpa using q.map_add_one 0, hq⟩

end Canon.Skein.SpaceBracket
