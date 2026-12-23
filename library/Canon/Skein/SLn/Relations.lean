/-
The defining relations between stated n-webs.
-/
import Canon.Skein.SLn.Pictures
import Canon.Skein.Algebra
import Canon.Lemmas.Garside.Inversion

/-!
# The relations of stated `SLₙ`-skein theory

A relation is a linear combination of webs that agree outside a coordinate ball of the thickened
surface, or a coordinate half-ball at a wall, and are standard pictures inside it.

## Main definitions

* `Skein.FramedWeb.HasPicture`, `Skein.FramedWeb.AgreeOutside`: a web is a given picture inside
  a ball, and two webs agree outside it.
* `Skein.FramedWeb.interiorRelators o n p`: the crossing, twist, trivial knot and sink–source
  relations, `p` standing for `q^(1/n)`.
* `Skein.FramedWeb.wallRelators o n v`: the four relations at a wall, `v` standing for
  `q^(1/(2n))`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.FramedWeb

open WebPicture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n : ℕ}

/-- The web `W` is, inside the image of the region `B` under `φ`, the image of the picture with
the oriented framed points `A`, the vertices `V` and the end points `T k` with the state `k`. -/
def HasPicture {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {P : Type*} [TopologicalSpace P]
    [ChartedSpace H' P] (W : FramedWeb I S n) (φ : P → S × ℝ) (B : Set P)
    (A : Set (TangentPair J P)) (V : Set P) (T : Fin n → Set P) : Prop :=
  W.frames ∩ pairsOver (φ '' B) = tangentPairMap φ '' (A ∩ pairsOver B) ∧
    W.vertices ∩ φ '' B = φ '' (V ∩ B) ∧ ∀ k, W.states k ∩ φ '' B = φ '' (T k ∩ B)

/-- The webs `W` and `W'` are the same outside `B`. -/
def AgreeOutside (B : Set (S × ℝ)) (W W' : FramedWeb I S n) : Prop :=
  W.frames \ pairsOver B = W'.frames \ pairsOver B ∧ W.vertices \ B = W'.vertices \ B ∧
    ∀ k, W.states k \ B = W'.states k \ B

/-- The webs `W i` agree outside an oriented coordinate ball of the thickened surface and are
inside it the pictures `A i` with the vertices `V i`. -/
def IsBallMove (o : Manifold.Orientation I S) {ι : Type*} (W : ι → FramedWeb I S n)
    (A : ι → Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))))
    (V : ι → Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 3) → S × ℝ, IsOrientedBall (thickenedOrientation o) φ ∧
    (∀ i, (W i).HasPicture φ standardBall (A i) (V i) fun _ => ∅) ∧
    ∀ i j, AgreeOutside (φ '' standardBall) (W i) (W j)

/-- The webs `W i` agree outside a coordinate half-ball at a wall, the image of the standard one
under `ψ × f` for an orientation-preserving chart `ψ` at a boundary point and a change of heights
`f`, are inside it the pictures `A i` with the vertices `V i` and the end points `T i`, and the
end points in it are consecutive: none of the others on this wall has a height between theirs. -/
def IsWallMove (o : Manifold.Orientation I S) {ι : Type*} (W : ι → FramedWeb I S n)
    (A : ι → Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)))
    (V : ι → Set (EuclideanHalfSpace 2 × ℝ))
    (T : ι → Fin n → Set (EuclideanHalfSpace 2 × ℝ)) : Prop :=
  ∃ (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ), IsOrientedHalfDisc o ψ ∧ IsHeightChange f ∧
    (∀ i, (W i).HasPicture (Prod.map ψ f) standardHalfBall (A i) (V i) (T i)) ∧
    (∀ i j, AgreeOutside (Prod.map ψ f '' standardHalfBall) (W i) (W j)) ∧
    ∀ i, NoEndBetween I ((W i).carrier \ Prod.map ψ f '' standardHalfBall) (ψ 0)
      {(ψ 0, f (-1))} {(ψ 0, f 1)}

variable (o : Manifold.Orientation I S) (n) {R : Type*} [CommRing R]

/-- The interior relations between `n`-webs, at `p = q^(1/n)`; here `[n]` is
`q^(n-1) + q^(n-3) + ⋯ + q^(1-n)`.

* `p X₊ - p⁻¹ X₋ = (q - q⁻¹) ‖`: a positive crossing, a negative one and two parallel strands.
* A full positive twist of the framing has the value `(-1)^(n-1) q^((n²-1)/n)`.
* A trivial circle has the value `(-1)^(n-1) [n]`.
* A sink next to a source is `(-q)^(n choose 2)` times the sum over the permutations `σ` of
  `(-q^((1-n)/n))^ℓ(σ)` times the positive braid of `σ`.

See more: le-yu-quantum-traces-sl p.28
Convention: p stands for q^(1/n), so q = p^n; the pictures are transported by orientation-preserving coordinate balls of the thickened surface; the positive kink is drawn as a straight strand with a full positive twist of the framing. -/
def interiorRelators (p : Rˣ) : Set (FramedWeb I S n →₀ R) :=
  {x | ∃ W : Fin 3 → FramedWeb I S n,
    IsBallMove o W ![crossing 1, crossing (-1), parallel] (fun _ => ∅) ∧
    x = Finsupp.single (W 0) (p : R) - Finsupp.single (W 1) ((p⁻¹ : Rˣ) : R) -
      Finsupp.single (W 2) (((p ^ n : Rˣ) : R) - (((p ^ n)⁻¹ : Rˣ) : R))} ∪
  {x | ∃ W : Fin 2 → FramedWeb I S n, IsBallMove o W ![twist, straight] (fun _ => ∅) ∧
    x = Finsupp.single (W 0) 1 -
      Finsupp.single (W 1) ((-1) ^ (n - 1) * ((p ^ (n ^ 2 - 1) : Rˣ) : R))} ∪
  {x | ∃ W : Fin 2 → FramedWeb I S n, IsBallMove o W ![unknot, ∅] (fun _ => ∅) ∧
    x = Finsupp.single (W 0) 1 - Finsupp.single (W 1) ((-1) ^ (n - 1) *
      ∑ k ∈ Finset.range n, (((p ^ n) ^ ((n : ℤ) - 1 - 2 * k) : Rˣ) : R))} ∪
  {x | ∃ (W₀ : FramedWeb I S n) (W : Equiv.Perm (Fin n) → FramedWeb I S n),
    IsBallMove o (fun i : Option (Equiv.Perm (Fin n)) => i.elim W₀ W)
      (fun i => i.elim (sinkSource n) braid) (fun i => i.elim sinkSourceVertices fun _ => ∅) ∧
    x = Finsupp.single W₀ 1 - ∑ σ : Equiv.Perm (Fin n), Finsupp.single (W σ)
      ((-((p ^ n : Rˣ) : R)) ^ n.choose 2 *
        (-((p ^ (1 - (n : ℤ)) : Rˣ) : R)) ^ Garside.Perm.invCount σ)}

/-- The constant `c_k = q^((n-1)/(2n)) (-q)^(n-1-k)` of a trivial arc at a wall, for the state
`k : Fin n`, at `v = q^(1/(2n))`. -/
def arcConstant (v : Rˣ) (k : Fin n) : Rˣ :=
  v ^ (n - 1) * (-(v ^ (2 * n))) ^ (n - 1 - (k : ℕ))

/-- The relations between stated `n`-webs at a wall, at `v = q^(1/(2n))`, with the ends in the
negative order of the wall.  States are `k : Fin n`, the conjugate state is `Fin.rev k`; `b` is
the orientation, which is arbitrary.

* An `n`-valent vertex next to the wall is `v^(-(n choose 2)(2n+1))` times the sum over the
  permutations `σ` of `(-q)^ℓ(σ)` times `n` strands ending on the wall, the `k`-th end from
  below with the state `σ (Fin.rev k)`.
* A trivial arc with the states `i` at the lower and `j` at the higher end is `c_i` if
  `i = Fin.rev j`, and `0` otherwise.
* An arc turning back in front of the wall is the sum over `i` of `c_(rev i)⁻¹` times two strands
  ending on the wall with the states `i` below and `Fin.rev i` above.
* A crossing next to the wall, the strand with the higher end over, with the states `i` below
  and `j` above, is `q^(-1/n)` times the sum of `q^δ(i,j)` times two strands with the states
  `j, i` and, if `j < i`, `q - q⁻¹` times two strands with the states `i, j`.

See more: le-yu-quantum-traces-sl p.28
See more: le-yu-quantum-traces-sl p.29
Convention: v is q^(1/(2n)); pictures are moved by orientation-preserving charts at boundary points times increasing height changes, heights increasing against the induced boundary orientation, their ends consecutive on their wall; k : Fin n stands for the state k + 1. -/
def wallRelators (v : Rˣ) : Set (FramedWeb I S n →₀ R) :=
  {x | ∃ (b : Bool) (W₀ : FramedWeb I S n) (W : Equiv.Perm (Fin n) → FramedWeb I S n),
    IsWallMove o (fun i : Option (Equiv.Perm (Fin n)) => i.elim W₀ W)
      (fun i => i.elim (vertexNearWall n b) fun _ => wallStrands n b)
      (fun i => i.elim {(halfPoint 1 0, 0)} fun _ => ∅)
      (fun i => i.elim (fun _ => ∅) fun σ => wallStates fun k => σ (Fin.rev k)) ∧
    x = Finsupp.single W₀ 1 - ∑ σ : Equiv.Perm (Fin n), Finsupp.single (W σ)
      (((v ^ (n.choose 2 * (2 * n + 1)))⁻¹ : Rˣ) *
        (-((v ^ (2 * n) : Rˣ) : R)) ^ Garside.Perm.invCount σ)} ∪
  {x | ∃ (b : Bool) (i j : Fin n) (W : Fin 2 → FramedWeb I S n),
    IsWallMove o W ![capAtWall b, ∅] (fun _ => ∅) ![wallStates ![i, j], fun _ => ∅] ∧
    x = Finsupp.single (W 0) 1 -
      Finsupp.single (W 1) (if i = Fin.rev j then (arcConstant n v i : R) else 0)} ∪
  {x | ∃ (b : Bool) (W₀ : FramedWeb I S n) (W : Fin n → FramedWeb I S n),
    IsWallMove o (fun i : Option (Fin n) => i.elim W₀ W)
      (fun i => i.elim (capNearWall b) fun _ => twoAtWall (!b) b) (fun _ => ∅)
      (fun i => i.elim (fun _ => ∅) fun k => wallStates ![k, Fin.rev k]) ∧
    x = Finsupp.single W₀ 1 -
      ∑ k : Fin n, Finsupp.single (W k) (((arcConstant n v (Fin.rev k))⁻¹ : Rˣ) : R)} ∪
  {x | ∃ (b : Bool) (i j : Fin n) (W : Fin 3 → FramedWeb I S n),
    IsWallMove o W ![crossingAtWall b, twoAtWall b b, twoAtWall b b] (fun _ => ∅)
      ![wallStates ![i, j], wallStates ![i, j], wallStates ![j, i]] ∧
    x = Finsupp.single (W 0) 1 -
      Finsupp.single (W 1) (if j < i then ((v ^ 2)⁻¹ : Rˣ) *
        (((v ^ (2 * n) : Rˣ) : R) - (((v ^ (2 * n))⁻¹ : Rˣ) : R)) else 0) -
      Finsupp.single (W 2) (if i = j then (((v ^ 2)⁻¹ * v ^ (2 * n) : Rˣ) : R)
        else (((v ^ 2)⁻¹ : Rˣ) : R))}

end Skein.FramedWeb
