import Canon.Topology.ThreeManifold.HeegaardFloer.AdmissibleDiagram
import Canon.Lemmas.HeegaardFloer.SmallDiagrams
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace PointedHeegaardDiagram

variable (D : PointedHeegaardDiagram)

/-- A diagram with no generator is admissible: the printed condition is empty.

See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
theorem isAdmissible_of_isEmpty [DecidableEq D.Point] [IsEmpty D.Generator] :
    D.IsAdmissible :=
  fun x => isEmptyElim x

/-- Where a generator exists, a diagram is admissible exactly when every positive periodic
domain (∂(∂(φ)|_α) = 0, coefficient zero at every basepoint) is the zero 2-chain.

See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3, and the periodic domain of pdf p. 16.
Catalogue: qt-def-admissible-heegaard-diagram. -/
theorem isAdmissible_iff_periodic [DecidableEq D.Point] [Nonempty D.Generator] :
    D.IsAdmissible ↔ ∀ φ : D.Region → ℤ, D.alphaBoundary φ = 0 →
      (∀ i, φ (D.basepoint i) = 0) → D.IsPositive φ → φ = 0 := by
  constructor
  · intro h φ hφ hw hpos
    obtain ⟨x⟩ := ‹Nonempty D.Generator›
    have hd : D.alphaBoundary φ = x.chain - x.chain := by rw [hφ, sub_self]
    exact h x φ ⟨hd, hw⟩ hpos
  · intro h x φ hφ hpos
    obtain ⟨hd, hw⟩ := hφ
    have hd' : D.alphaBoundary φ = x.chain - x.chain := hd
    exact h φ (by rw [hd', sub_self]) hw hpos

/-- A generator has exactly one of its points on every α circle: it has as many points as
there are α circles, and every α circle holds one of them. -/
theorem generator_existsUnique_alphaOf (x : D.Generator) (i : Fin (D.g + D.k - 1)) :
    ∃! p, p ∈ x.points ∧ D.alphaOf p = i := by
  classical
  have himg : x.points.image D.alphaOf = Finset.univ := by
    ext j
    simpa using x.alpha_mem j
  have hinj : Set.InjOn D.alphaOf x.points :=
    Finset.card_image_iff.1 (by rw [himg, Finset.card_univ, Fintype.card_fin, x.card_points])
  obtain ⟨p, hp, hpi⟩ := x.alpha_mem i
  exact ⟨p, ⟨hp, hpi⟩, fun q hq => hinj hq.1 hp (hq.2.trans hpi.symm)⟩

/-- A generator has exactly one of its points on every β circle. -/
theorem generator_existsUnique_betaOf (x : D.Generator) (j : Fin (D.g + D.k - 1)) :
    ∃! p, p ∈ x.points ∧ D.betaOf p = j := by
  classical
  have himg : x.points.image D.betaOf = Finset.univ := by
    ext i
    simpa using x.beta_mem i
  have hinj : Set.InjOn D.betaOf x.points :=
    Finset.card_image_iff.1 (by rw [himg, Finset.card_univ, Fintype.card_fin, x.card_points])
  obtain ⟨p, hp, hpj⟩ := x.beta_mem j
  exact ⟨p, ⟨hp, hpj⟩, fun q hq => hinj hq.1 hp (hq.2.trans hpj.symm)⟩

end PointedHeegaardDiagram

namespace PointedHeegaardDiagram.AdmissibleSanity

open Relation

open PointedHeegaardDiagram.Examples

/-- The generator `p` of the lens space diagram.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
def lensP : lensSpace.Generator where
  points := {Pt.p}
  card_points := rfl
  alpha_mem := by decide
  beta_mem := by decide

/-- The generator `q` of the lens space diagram.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
def lensQ : lensSpace.Generator where
  points := {Pt.q}
  card_points := rfl
  alpha_mem := by decide
  beta_mem := by decide

/-- The generator `p` of the two-point diagram of S¹ × S² (either basepoint).
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
def s1s2P : twoPointS1S2.Generator where
  points := {Pt.p}
  card_points := rfl
  alpha_mem := by decide
  beta_mem := by decide

/-- The generator `p` of the two-point diagram of S¹ × S² with the basepoint in a bigon.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
def bigonP : twoPointS1S2InBigon.Generator where
  points := {Pt.p}
  card_points := rfl
  alpha_mem := by decide
  beta_mem := by decide

/-- The generator `p` of the sphere with two basepoints.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
def sphereP : genusZeroTwoPoints.Generator where
  points := {Pt.p}
  card_points := rfl
  alpha_mem := by decide
  beta_mem := by decide

/-- The generator `q` of the sphere with two basepoints.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
def sphereQ : genusZeroTwoPoints.Generator where
  points := {Pt.q}
  card_points := rfl
  alpha_mem := by decide
  beta_mem := by decide

/-- Non-example: on the sphere with two basepoints, both points together are no generator
(g + k − 1 = 1 point is asked, one on the α circle).
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
theorem not_generator_pq (x : genusZeroTwoPoints.Generator) : x.points ≠ {Pt.p, Pt.q} := by
  intro h
  have := x.card_points
  rw [h] at this
  exact absurd this (by decide)

/-- Non-example: the diagram of S¹ × S² with α and β disjoint has no generator (its α circle
contains no point of α ∩ β).
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
theorem zeroPoint_isEmpty_generator : IsEmpty zeroPointS1S2.Generator :=
  ⟨fun x => by
    obtain ⟨p, -, -⟩ := x.alpha_mem ⟨0, by decide⟩
    exact p.elim⟩

/-- The 0-chain of a generator: value 1 at its point, 0 at the other.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
theorem lensP_chain : lensP.chain Pt.p = 1 ∧ lensP.chain Pt.q = 0 := by
  decide

/-- On the lens space diagram, ∂(∂(φ)|_α) at `p` is `2 (φ(V) − φ(U))` for every 2-chain φ.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
theorem lens_alphaBoundary_p (φ : LensRegion → ℤ) :
    lensSpace.alphaBoundary φ Pt.p = 2 * (φ .V - φ .U) := by
  rw [alphaBoundary, sum_arc2]
  simp [twoArcEnds, alphaPart]
  ring

/-- On the two-point diagram of S¹ × S², ∂(∂(φ)|_α) at `p` is `2 φ(A) − φ(B) − φ(B')`.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
theorem s1s2_alphaBoundary_p (φ : ABRegion → ℤ) :
    twoPointS1S2.alphaBoundary φ Pt.p = 2 * φ .A - φ .B - φ .B' := by
  rw [alphaBoundary, sum_arc2]
  simp [twoArcEnds, alphaPart]
  ring

/-- The region `V` of the lens space diagram, as a 2-chain.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
def lensV : LensRegion → ℤ
  | .U => 0
  | .V => 1

/-- The value computed: ∂(∂(V)|_α) = 2p − 2q on the lens space diagram (an unsigned reading of
the boundary would give zero).
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
theorem lens_alphaBoundary_V :
    lensSpace.alphaBoundary lensV Pt.p = 2 ∧ lensSpace.alphaBoundary lensV Pt.q = -2 := by
  decide

/-- The 2-chain A + 2B' on the two-point diagram of S¹ × S².
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
def annulusPlusTwoB' : ABRegion → ℤ
  | .A => 1
  | .B => 0
  | .B' => 2

/-- The value computed: ∂(A + 2B')|_α has coefficient −1 on each α arc.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
theorem alphaPart_annulusPlusTwoB' :
    twoPointS1S2.alphaPart annulusPlusTwoB' Arc2.one = -1 ∧
      twoPointS1S2.alphaPart annulusPlusTwoB' Arc2.two = -1 := by
  decide

/-- The 2-chain B − B' on the two-point diagram of S¹ × S².
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
def bMinusB' : ABRegion → ℤ
  | .A => 0
  | .B => 1
  | .B' => -1

/-- On the lens space diagram π₂(p, q) is empty: ∂(∂(φ)|_α) at `p` is even, while q − p is −1
there.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
theorem lens_domains_pq_empty : lensSpace.domains lensP lensQ = ∅ := by
  ext φ
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  have h1 := congrFun h Pt.p
  have h2 : (lensQ.chain - lensP.chain) Pt.p = -1 := by decide
  rw [h2, lens_alphaBoundary_p] at h1
  omega

/-- The bigon (true, true) of the sphere with two basepoints, as a 2-chain.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
def bigonTT : Bool × Bool → ℤ := fun r => if r = (true, true) then 1 else 0

/-- The bigon (false, true) of the sphere with two basepoints, as a 2-chain.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
def bigonFT : Bool × Bool → ℤ := fun r => if r = (false, true) then 1 else 0

/-- The bigon (true, true) is a domain from `p` to `q`, and not from `q` to `p` (the sign y − x
of the print).
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
theorem bigonTT_mem_domains :
    bigonTT ∈ genusZeroTwoPoints.domains sphereP sphereQ ∧
      bigonTT ∉ genusZeroTwoPoints.domains sphereQ sphereP := by
  refine ⟨?_, ?_⟩
  · show genusZeroTwoPoints.alphaBoundary bigonTT = sphereQ.chain - sphereP.chain
    decide
  · show ¬ genusZeroTwoPoints.alphaBoundary bigonTT = sphereP.chain - sphereQ.chain
    decide

/-- The bigon (true, true) holds the first basepoint: it lies in π₂(p, q) but not in π⁰₂(p, q).
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
theorem bigonTT_not_mem_domainsZero :
    bigonTT ∉ genusZeroTwoPoints.domainsZero sphereP sphereQ := by
  rintro ⟨-, hw⟩
  exact absurd (hw 0) (by decide)

/-- The bigon (false, true) holds no basepoint: it lies in π⁰₂(q, p).
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
theorem bigonFT_mem_domainsZero :
    bigonFT ∈ genusZeroTwoPoints.domainsZero sphereQ sphereP := by
  refine ⟨?_, ?_⟩
  · show genusZeroTwoPoints.alphaBoundary bigonFT = sphereP.chain - sphereQ.chain
    decide
  · decide

/-- A + 2B' is positive; B − B' is not.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
theorem isPositive_examples :
    twoPointS1S2.IsPositive annulusPlusTwoB' ∧ ¬ twoPointS1S2.IsPositive bMinusB' := by
  refine ⟨?_, ?_⟩
  · intro r
    cases r <;> decide
  · intro h
    exact absurd (h .B') (by decide)

/-- The lens space diagram is admissible.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
theorem lensSpace_isAdmissible : lensSpace.IsAdmissible := by
  intro x φ hφ _
  obtain ⟨hd, hw⟩ := hφ
  have hd' : lensSpace.alphaBoundary φ = x.chain - x.chain := hd
  have h1 := congrFun hd' Pt.p
  rw [sub_self, lens_alphaBoundary_p] at h1
  have hU : φ .U = 0 := hw 0
  have hV : φ .V = 0 := by simp only [Pi.zero_apply] at h1; omega
  funext r
  cases r
  · exact hU
  · exact hV

/-- The two-point diagram of S¹ × S² with the basepoint in the annulus is admissible: its
periodic domain B − B' is positive on some region and negative on another.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
theorem twoPointS1S2_isAdmissible : twoPointS1S2.IsAdmissible := by
  intro x φ hφ hpos
  obtain ⟨hd, hw⟩ := hφ
  have hd' : twoPointS1S2.alphaBoundary φ = x.chain - x.chain := hd
  have h1 := congrFun hd' Pt.p
  rw [sub_self, s1s2_alphaBoundary_p] at h1
  have hA : φ .A = 0 := hw 0
  have hB := hpos .B
  have hB' := hpos .B'
  simp only [Pi.zero_apply] at h1
  funext r
  cases r
  · exact hA
  · show φ .B = 0
    omega
  · show φ .B' = 0
    omega

/-- B − B' is a periodic domain of the two-point diagram of S¹ × S² (it lies in π⁰₂(p, p)) that
is not zero: admissibility does not ask every periodic domain to vanish, only every positive one.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
theorem bMinusB'_mem_domainsZero :
    bMinusB' ∈ twoPointS1S2.domainsZero s1s2P s1s2P ∧ bMinusB' ≠ 0 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show twoPointS1S2.alphaBoundary bMinusB' = s1s2P.chain - s1s2P.chain
    decide
  · decide
  · intro h
    exact absurd (congrFun h .B) (by decide)

/-- With the basepoint in the bigon `B`, the diagram of S¹ × S² is not admissible: A + 2B' is a
positive nonzero domain in π⁰₂(p, p).
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
theorem twoPointS1S2InBigon_not_isAdmissible : ¬ twoPointS1S2InBigon.IsAdmissible := by
  intro h
  have hd : annulusPlusTwoB' ∈ twoPointS1S2InBigon.domainsZero bigonP bigonP := by
    refine ⟨?_, ?_⟩
    · show twoPointS1S2InBigon.alphaBoundary annulusPlusTwoB' = bigonP.chain - bigonP.chain
      decide
    · decide
  have hpos : twoPointS1S2InBigon.IsPositive annulusPlusTwoB' := by
    intro r
    cases r <;> decide
  have h0 := congrFun (h bigonP annulusPlusTwoB' hd hpos) .A
  exact absurd h0 (by decide)

/-- The empty case: the diagram of S¹ × S² with α and β disjoint has no generator, so
it is admissible as printed, though the region `R2` is a positive nonzero periodic domain.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
theorem zeroPointS1S2_isAdmissible_vacuous :
    zeroPointS1S2.IsAdmissible ∧
      ∃ φ : TwoRegion → ℤ, zeroPointS1S2.alphaBoundary φ = 0 ∧
        (∀ i, φ (zeroPointS1S2.basepoint i) = 0) ∧ zeroPointS1S2.IsPositive φ ∧ φ ≠ 0 := by
  refine ⟨?_, fun r => if r = .R2 then 1 else 0, ?_, ?_, ?_, ?_⟩
  · have := zeroPoint_isEmpty_generator
    exact isAdmissible_of_isEmpty zeroPointS1S2
  · funext x
    exact x.elim
  · decide
  · intro r
    cases r <;> decide
  · intro h
    exact absurd (congrFun h .R2) (by decide)

/-- The periodic-domain form, applied: on the lens space diagram every positive periodic
domain vanishes.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
theorem lensSpace_periodic (φ : LensRegion → ℤ) (h0 : lensSpace.alphaBoundary φ = 0)
    (hw : ∀ i, φ (lensSpace.basepoint i) = 0) (hpos : lensSpace.IsPositive φ) : φ = 0 := by
  have : Nonempty lensSpace.Generator := ⟨lensP⟩
  exact (isAdmissible_iff_periodic lensSpace).1 lensSpace_isAdmissible φ h0 hw hpos

/-- On the sphere with two basepoints, ∂(∂(φ)|_α) at `p` is
`φ(F, T) − φ(T, T) + φ(T, F) − φ(F, F)`.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
theorem sphere_alphaBoundary_p (φ : Bool × Bool → ℤ) :
    genusZeroTwoPoints.alphaBoundary φ Pt.p =
      φ (false, true) - φ (true, true) + φ (true, false) - φ (false, false) := by
  rw [alphaBoundary, sum_arc2]
  simp [twoArcEnds, alphaPart]
  ring

/-- The sphere with two basepoints (k = 2) is admissible.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
theorem genusZeroTwoPoints_isAdmissible : genusZeroTwoPoints.IsAdmissible := by
  intro x φ hφ hpos
  obtain ⟨hd, hw⟩ := hφ
  have hd' : genusZeroTwoPoints.alphaBoundary φ = x.chain - x.chain := hd
  have h1 := congrFun hd' Pt.p
  rw [sub_self, sphere_alphaBoundary_p] at h1
  simp only [Pi.zero_apply] at h1
  have hTT : φ (true, true) = 0 := hw 0
  have hFF : φ (false, false) = 0 := hw 1
  have hFT := hpos (false, true)
  have hTF := hpos (true, false)
  funext r
  obtain ⟨s, t⟩ := r
  cases s <;> cases t
  · exact hFF
  · show φ (false, true) = 0
    omega
  · show φ (true, false) = 0
    omega
  · exact hTT

/-- The negative of a 2-chain has the negative boundary.

See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.
Catalogue: qt-def-admissible-heegaard-diagram. -/
theorem alphaBoundary_neg (D : PointedHeegaardDiagram) [DecidableEq D.Point]
    (φ : D.Region → ℤ) (x : D.Point) :
    D.alphaBoundary (-φ) x = -(D.alphaBoundary φ x) := by
  simp only [alphaBoundary, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  cases D.alphaEnds a with
  | none => simp
  | some e => simp only [alphaPart, Pi.neg_apply, Option.elim]; ring

/-- Printed use (pdf p. 16): on an admissible diagram with a generator, a nonzero periodic
domain with coefficient zero at every basepoint takes a positive value on some region and a
negative value on another.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, pdf p. 16.
Catalogue: qt-def-admissible-heegaard-diagram. -/
theorem both_signs_of_isAdmissible (D : PointedHeegaardDiagram) [DecidableEq D.Point]
    [Nonempty D.Generator] (hD : D.IsAdmissible) (φ : D.Region → ℤ)
    (h0 : D.alphaBoundary φ = 0) (hw : ∀ i, φ (D.basepoint i) = 0) (hne : φ ≠ 0) :
    (∃ r, 0 < φ r) ∧ ∃ r, φ r < 0 := by
  have hP := (isAdmissible_iff_periodic D).1 hD
  refine ⟨?_, ?_⟩
  · by_contra hc
    simp only [not_exists, not_lt] at hc
    have h0' : D.alphaBoundary (-φ) = 0 := by
      funext x
      rw [alphaBoundary_neg, congrFun h0 x, Pi.zero_apply, neg_zero]
    have hz := hP (-φ) h0' (fun i => by simp [hw i]) (fun r => by simpa using hc r)
    exact hne (neg_eq_zero.1 hz)
  · by_contra hc
    simp only [not_exists, not_lt] at hc
    exact hne (hP φ h0 hw hc)

/-- The grid diagram of the unknot with two rows and two columns has exactly two generators:
the two ways of choosing one crossing on each α circle and on each β circle.  Two crossings on
one α circle, or three crossings, are no generator. -/
theorem torusGrid_generator_iff (s : Finset Cell) :
    (∃ x : torusGrid.Generator, x.points = s) ↔
      s = {⟨0, 0⟩, ⟨1, 1⟩} ∨ s = {⟨0, 1⟩, ⟨1, 0⟩} := by
  constructor
  · rintro ⟨x, rfl⟩
    have h : ∀ t : Finset Cell, t.card = 1 + 2 - 1 →
        (∀ i, ∃ p ∈ t, torusGrid.alphaOf p = i) → (∀ j, ∃ p ∈ t, torusGrid.betaOf p = j) →
        t = {⟨0, 0⟩, ⟨1, 1⟩} ∨ t = {⟨0, 1⟩, ⟨1, 0⟩} := by
      decide
    exact h x.points x.card_points x.alpha_mem x.beta_mem
  · rintro (rfl | rfl)
    · exact ⟨⟨_, by decide, by decide, by decide⟩, rfl⟩
    · exact ⟨⟨_, by decide, by decide, by decide⟩, rfl⟩

/-- On the grid diagram, ∂(∂(φ)|_α) at the crossing `c_{00}` is
`φ(R_{01}) − φ(R_{11}) − φ(R_{00}) + φ(R_{10})`: the α arc arriving there has the squares
`R_{01}` and `R_{11}` on its two sides, the α arc leaving there the squares `R_{00}` and
`R_{10}`. -/
theorem grid_alphaBoundary (φ : Cell → ℤ) :
    torusGrid.alphaBoundary φ ⟨0, 0⟩ = φ ⟨0, 1⟩ - φ ⟨1, 1⟩ - φ ⟨0, 0⟩ + φ ⟨1, 0⟩ := by
  rw [alphaBoundary, sum_cell]
  simp [alphaPart]
  ring

/-- The grid diagram of the unknot (genus one, two basepoints, two circles in each family) is
admissible: a periodic domain that vanishes on the two squares with a basepoint has opposite
coefficients on the two other squares. -/
theorem torusGrid_isAdmissible : torusGrid.IsAdmissible := by
  intro x φ hφ hpos
  obtain ⟨hd, hw⟩ := hφ
  have hd' : torusGrid.alphaBoundary φ = x.chain - x.chain := hd
  have h1 := congrFun hd' ⟨0, 0⟩
  rw [sub_self, grid_alphaBoundary] at h1
  simp only [Pi.zero_apply] at h1
  have h00 : φ ⟨0, 0⟩ = 0 := hw 0
  have h11 : φ ⟨1, 1⟩ = 0 := hw 1
  have h01 := hpos ⟨0, 1⟩
  have h10 := hpos ⟨1, 0⟩
  have key : ∀ r : Cell, r = ⟨0, 0⟩ ∨ r = ⟨0, 1⟩ ∨ r = ⟨1, 0⟩ ∨ r = ⟨1, 1⟩ := by decide
  funext r
  rcases key r with rfl | rfl | rfl | rfl
  · exact h00
  · show φ ⟨0, 1⟩ = 0
    omega
  · show φ ⟨1, 0⟩ = 0
    omega
  · exact h11

end PointedHeegaardDiagram.AdmissibleSanity
