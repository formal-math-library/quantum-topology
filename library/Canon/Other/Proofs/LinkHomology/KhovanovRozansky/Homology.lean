import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.Resolution
import Mathlib.Data.Finset.SymmDiff

/-!
# Khovanov–Rozansky sl(n) homology of a link diagram

The complex of a diagram is the cube of its resolutions: at a crossing it goes from one
resolution to the other by `χ₀` or `χ₁` tensored with the identity of the other factors. After
taking the cohomology of each factorization it is a complex of graded rational vector spaces,
whose cohomology is the homology of the diagram.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky



variable (n : ℕ) (D : LinkDiagram)

/-- A chain of the cube: a chain of the factorization of each resolution, a resolution being given
by the set of crossings with a wide edge. -/
abbrev CubeChain : Type := Finset (Fin D.numCrossings) → ResolutionChain D

/-- The parity and the place in its basis `(∅, ab)` or `(a, b)` of a set of the two rows of a
crossing. -/
def localIndex (T : Finset (Fin 2)) : Fin 2 × Fin 2 :=
  (Fin.ofNat 2 T.card, if (1 : Fin 2) ∈ T then 1 else 0)

/-- The rows of the crossing `c` in a set of rows. -/
def localPart (c : Fin D.numCrossings) (S : Finset (Fin (numRows D))) : Finset (Fin 2) :=
  Finset.univ.filter fun t => crossingRow D c t ∈ S

/-- The set of rows `S` with its rows at the crossing `c` replaced by `T`. -/
def replacePart (c : Fin D.numCrossings) (S : Finset (Fin (numRows D))) (T : Finset (Fin 2)) :
    Finset (Fin (numRows D)) :=
  (S \ Finset.univ.image (crossingRow D c)) ∪ T.image (crossingRow D c)

/-- The two matrices of a map at a crossing as one matrix indexed by sets of its rows. -/
def localEntry {R : Type*} [Zero R] (U : Fin 2 → Matrix (Fin 2) (Fin 2) R)
    (T' T : Finset (Fin 2)) : R :=
  if (localIndex T').1 = (localIndex T).1 then
    U (localIndex T).1 (localIndex T').2 (localIndex T).2
  else 0

/-- The tensor product of the map with matrices `U` at the crossing `c` and the identity at all
other factors. -/
def crossingMap (c : Fin D.numCrossings) (U : Fin 2 → Matrix (Fin 2) (Fin 2) (MarkRing D)) :
    ResolutionChain D →ₗ[ℚ] ResolutionChain D where
  toFun f S := ∑ T, localEntry U (localPart D c S) T * f (replacePart D c S T)
  map_add' f g := by
    funext S
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' q f := by
    funext S
    simp [Finset.smul_sum]

/-- The edge map at the crossing `c`: `χ₁`, from the wide edge to the arcs, at a right-handed
crossing and `χ₀`, from the arcs to the wide edge, at a left-handed one. -/
def edgeMap (c : Fin D.numCrossings) : ResolutionChain D →ₗ[ℚ] ResolutionChain D :=
  crossingMap D c <|
    if D.isPositive c then
      chiOne n (cornerVariable D c 0) (cornerVariable D c 1) (cornerVariable D c 2)
        (cornerVariable D c 3)
    else
      chiZero n (cornerVariable D c 0) (cornerVariable D c 1) (cornerVariable D c 2)
        (cornerVariable D c 3)

/-- The differential of each factorization in the cube. -/
def factorizationDifferential : CubeChain D →ₗ[ℚ] CubeChain D :=
  LinearMap.pi fun s => (resolutionDifferential D n s).comp (LinearMap.proj s)

/-- The differential of the cube: the signed sum of the edge maps. An edge at `c` ends at the
resolution `s` when `c` is wide in `s` and left-handed or smoothed in `s` and right-handed; its
sign is `-1` to the number of wide edges at crossings after `c`, which is the sign rule of a
tensor product of complexes. This is the case of a link diagram, with one mark on each edge, of
the differential of the complex of a marked tangle diagram. -/
def linkCubeDifferential : CubeChain D →ₗ[ℚ] CubeChain D :=
  LinearMap.pi fun s => ∑ c,
    if (c ∈ s ↔ D.isPositive c = false) then
      ((-1 : ℚ) ^ (s.filter fun b => c < b).card) •
        (edgeMap n D c).comp (LinearMap.proj (symmDiff s {c}))
    else 0

/-- The homological degree of a resolution: a wide edge counts `-1` at a right-handed crossing
and `1` at a left-handed one, an oriented smoothing `0`. -/
def resolutionHeight (s : Finset (Fin D.numCrossings)) : ℤ :=
  ∑ c ∈ s, if D.isPositive c then -1 else 1

/-- The quantum shift of a resolution: `{n}` at a wide edge and `{n - 1}` at an oriented
smoothing of a right-handed crossing, `{-n}` and `{1 - n}` at a left-handed one. -/
def resolutionShift (s : Finset (Fin D.numCrossings)) : ℤ :=
  ∑ c, if D.isPositive c then (if c ∈ s then (n : ℤ) else n - 1)
    else (if c ∈ s then -(n : ℤ) else 1 - n)

/-- The chains of the cube of homological degree `i`, quantum degree `j` and parity `p` of the
factorizations; `{m}` raises the quantum degree by `m`. -/
def cubePart (p : ZMod 2) (i j : ℤ) : Submodule ℚ (CubeChain D) where
  carrier := {f | ∀ s, (resolutionHeight D s ≠ i → f s = 0) ∧
    f s ∈ resolutionPart D n s p (j - resolutionShift n D s)}
  zero_mem' s := ⟨fun _ => rfl, zero_mem _⟩
  add_mem' hf hg s :=
    ⟨fun h => by simp [(hf s).1 h, (hg s).1 h], add_mem (hf s).2 (hg s).2⟩
  smul_mem' q f hf s := ⟨fun h => by simp [(hf s).1 h], Submodule.smul_mem _ q (hf s).2⟩

/-- The chains in degree `(i, j)` that are cycles of every factorization. -/
def factorizationCycles (i j : ℤ) : Submodule ℚ (CubeChain D) :=
  cubePart n D (resolutionParity D) i j ⊓ LinearMap.ker (factorizationDifferential n D)

/-- The chains in degree `(i, j)` that are boundaries in every factorization. -/
def factorizationBoundaries (i j : ℤ) : Submodule ℚ (CubeChain D) :=
  (cubePart n D (resolutionParity D + 1) i (j - (n + 1))).map (factorizationDifferential n D)

/-- The representatives of the cocycles of the complex of the spaces `H(Γ)` in degree
`(i, j)`: factorization cycles that the cube differential sends to boundaries. -/
def complexCycles (i j : ℤ) : Submodule ℚ (CubeChain D) :=
  factorizationCycles n D i j ⊓ (factorizationBoundaries n D (i + 1) j).comap (linkCubeDifferential n D)

/-- The representatives of the coboundaries of the complex of the spaces `H(Γ)` in degree
`(i, j)`. -/
def complexBoundaries (i j : ℤ) : Submodule ℚ (CubeChain D) :=
  factorizationBoundaries n D i j ⊔
    (factorizationCycles n D (i - 1) j).map (linkCubeDifferential n D)

/-- Khovanov–Rozansky homology `H_n^{i,j}(D)` of a link diagram: in the complex
`C(D)` each factorization `C(Γ)` is replaced by its cohomology `H(Γ)`, and this is the cohomology
in degree `i` and quantum degree `j` of the complex of graded rational vector spaces so obtained.
On p.83 the source speaks of components, whose number differs from that of Seifert circles by the
number of crossings mod 2.



-/
def khovanovRozanskyHomology (i j : ℤ) : Type :=
  complexCycles n D i j ⧸ (complexBoundaries n D i j).comap (complexCycles n D i j).subtype

instance (i j : ℤ) : AddCommGroup (khovanovRozanskyHomology n D i j) :=
  inferInstanceAs (AddCommGroup (_ ⧸ _))

instance (i j : ℤ) : Module ℚ (khovanovRozanskyHomology n D i j) :=
  inferInstanceAs (Module ℚ (_ ⧸ _))

end Canon.LinkHomology.KhovanovRozansky
