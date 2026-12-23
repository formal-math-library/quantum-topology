import Canon.RingTheory.Perfectoid.Tilt

universe u

namespace PerfectoidTilt

variable (R : Type u) [CommRing R] (p : ℕ)

/-- A compatible system of `p`-power roots of `ϖ ∈ R`: an element `ϖ♭` of the tilt
`R♭ = lim_{x ↦ xᵖ} R` with `(ϖ♭)♯ = ϖ`, i.e. a sequence `(ϖ^{1/pⁿ})ₙ` in `R` with `ϖ^{1/p⁰} = ϖ` and
`(ϖ^{1/pⁿ⁺¹})ᵖ = ϖ^{1/pⁿ}`. Not unique in general (the type may have several elements, or none).
See more: Scholze, *Perfectoid spaces*, Remark 3.5.
Catalogue: nt-not-compatible-system-of-p-power-roots-of. -/
def CompatibleRoots (ϖ : R) : Type u :=
  {x : PerfectoidTilt R p // sharp x = ϖ}

namespace CompatibleRoots

variable {R p} {ϖ : R}

/-- The element `ϖ♭` of the tilt `R♭ = lim_{x ↦ xᵖ} R` determined by `ϖ` together with a
compatible system of its `p`-power roots.
See more: Scholze, *Perfectoid spaces*, Remark 3.5.
Catalogue: nt-not-compatible-system-of-p-power-roots-of. -/
def flat (c : CompatibleRoots R p ϖ) : PerfectoidTilt R p :=
  c.1

/-- The `pⁿ`-th root `ϖ^{1/pⁿ}` of `ϖ` in a compatible system, the `n`-th coordinate of `ϖ♭`,
which is `((ϖ♭)^{1/pⁿ})♯`.
See more: Scholze, *Perfectoid spaces*, Remark 3.5.
Catalogue: nt-not-compatible-system-of-p-power-roots-of. -/
def root (c : CompatibleRoots R p ϖ) (n : ℕ) : R :=
  coeff n c.flat

variable (R p) in
/-- The source's convention: an element `ϖ♭` of the tilt, with `ϖ` redefined as `(ϖ♭)♯`, comes
with the compatible system of `p`-power roots `((ϖ♭)^{1/pⁿ})♯` of `ϖ`.
See more: Scholze, *Perfectoid spaces*, Remark 3.5.
Catalogue: nt-not-compatible-system-of-p-power-roots-of. -/
def ofFlat (x : PerfectoidTilt R p) : CompatibleRoots R p (sharp x) :=
  ⟨x, rfl⟩

end CompatibleRoots

end PerfectoidTilt
