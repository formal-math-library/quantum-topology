import Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra
import Canon.Topology.Knot.FiniteType.JacobiDiagram.Pairing
import Canon.Topology.Knot.Kontsevich.Basic
import Canon.Topology.Knot.Diagram.Basic
import Canon.Topology.Knot.LinkingNumber

noncomputable section

open Set Real
open scoped ContDiff

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝕆" => TangleSkeleton.linesCircles 0 1
local notation "𝕎" => TangleSkeleton.withCircles (TangleSkeleton.twist 0) 1
local notation "𝟎" => Fin.mk 0 Nat.one_pos

namespace JacobiSpace

variable (R : Type*) [CommRing R] (X : TangleSkeleton) (Y : Type*)

/-- The augmentation `ε : A(X ∪ Y) → R`, the coefficient of the empty diagram: `ε(∅) = 1` and `ε`
kills every nonempty diagram, the projection onto the degree-`0` part `R · ∅`. It descends as every
relator but renaming has only nonempty diagrams, and renaming keeps a diagram (non)empty. On `A(∅)`
(`X = twist 0`, `Y = Empty`) it is LMO's `ε`, on `A(○)` the counit of Bar-Natan's Proposition 3.8.
See more: le-murakami-ohtsuki, §4.2, unnumbered.
Catalogue: qt-def-the-augmentation-map. -/
def augmentation : JacobiSpace R X Y →ₗ[R] R :=
  (Submodule.span R {r | JacobiDiagram.Relator R true r}).liftQ
    (Finsupp.lapply (JacobiDiagram.empty X Y)) <| Submodule.span_le.2 fun r hr => by
    classical
    have key : ∀ D : JacobiDiagram X Y, D = .empty X Y ↔ ∀ e, D.pair e = e := fun D =>
      ⟨fun h e => by subst h; rfl, fun h => JacobiDiagram.ext
        (Finset.eq_empty_of_forall_notMem fun e => (D.pair_eq_self e).1 (h e)) (funext h)⟩
    have rel : ∀ {σ D D'}, JacobiDiagram.IsRelabel σ D D' → (D = .empty X Y ↔ D' = .empty X Y) :=
      fun {σ D D'} h => by
        rw [key, key]
        exact ⟨fun hD e => by simpa only [hD, Equiv.apply_symm_apply] using h (σ.symm e),
          fun hD e => σ.injective (by rw [← h, hD])⟩
    have hne : ∀ {D : JacobiDiagram X Y} {e}, D.pair e ≠ e → D ≠ .empty X Y :=
      fun h hD => h ((key _).1 hD _)
    simp only [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.lapply_apply]
    rcases hr with ⟨⟨σ, h, -⟩⟩ | ⟨-, ⟨v, hv, h⟩⟩ | ⟨-, ⟨u, w, huw, h₁, h₂, h₃⟩⟩ |
      @⟨S, T, U, ⟨v, j, t, t', htt, hS, -, hTU, hT⟩⟩
    · simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply, rel h, sub_self]
    · have hD := hne fun h' => (JacobiDiagram.pair_eq_self _ _).1 h' hv
      have hD' : _ ≠ JacobiDiagram.empty X Y := fun h' => hD ((rel h).2 h')
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, hD, hD', if_false, add_zero]
    · have hD := hne fun h' => huw (JacobiDiagram.HalfEdge.inner.inj (h'.symm.trans h₁)).1
      have hD₂ : _ ≠ _ := fun h' => hD ((rel h₂).2 h')
      have hD₃ : _ ≠ JacobiDiagram.empty X Y := fun h' => hD₂ ((rel h₃).2 h')
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, hD, hD₂, hD₃, if_false,
        add_zero]
    · have hT' := hne (e := .foot j t) fun h' => by
        rw [hT, if_pos rfl] at h'
        split_ifs at h'
        · exact absurd (JacobiDiagram.HalfEdge.foot.inj h').2 htt.ne'
        · have h'' := congrArg S.pair (h'.trans hS.symm)
          rw [JacobiDiagram.pair_pair, JacobiDiagram.pair_pair] at h''
          exact absurd (JacobiDiagram.HalfEdge.inner.inj h'').2 (by decide)
      have hU : _ ≠ JacobiDiagram.empty X Y := fun h' => hT' ((rel hTU).2 h')
      simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply, hne (e := .inner v 0) (by rw [hS]; exact fun h' => by cases h'), hT',
        hU, if_false, sub_zero, add_zero]

end JacobiSpace

namespace FramedTangle

/-- `L` is the disconnected `q`-fold cabling `K^{⊗q}` of the framed knot `K`: the `q`-component link
of the parallels `K + k ε ν / ‖ν‖` (`k < q`, `ν` the framing, the copy `0` is `K`), each framed by
`ν`, in a thin embedded band (`FramedTangle.IsDisconnectedCabling`); `K^{⊗0}` is the empty link.
See more: bar-natan-vassiliev-invariants, Definition 6.21.
Catalogue: qt-def-disconnected-q-fold-cabling-of-a-framed-knot. -/
def IsDisconnectedKnotCabling (K : FramedTangle 𝕆) (q : ℕ)
    (L : FramedTangle (TangleSkeleton.withCircles 𝕆 q)) : Prop :=
  K.IsDisconnectedCabling 𝟎 q L

/-- `K'` is the `q`-th connected cabling `ψ^q(K)` of the framed knot `K` (`q ≠ 0`):
`ψ^q(K)(z) = K(z^q) + ε z ν(z^q)` for the complex structure `ν ↦ w` of the normal bundle
(`(K', ν, w)` a positive frame), i.e. `s ↦ K(e^{iqs}) + ε (cos s ν + sin s w)(e^{iqs})`, framed by
`ν(e^{iqs})`, the solid tube of radius `ε` around `K` embedded. For `q < 0` it runs along `K`
backwards.
See more: bar-natan-vassiliev-invariants, Definition 3.13.
Catalogue: qt-def-connected-cabling-adams-operation-of-a-framed-knot. -/
def IsAdamsCabling (K : FramedTangle 𝕆) (q : ℤ) (K' : FramedTangle 𝕆) : Prop :=
  q ≠ 0 ∧ K'.width = K.width ∧ K'.height = K.height ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ w : Circle → ℝ³,
    ContDiff ℝ ∞ (fun t => w (Circle.exp t)) ∧ (∀ t, 0 < Matrix.det (Matrix.of
      ![WithLp.ofLp (deriv (fun t => K.circ 𝟎 (Circle.exp t)) t),
        WithLp.ofLp (K.circFrame 𝟎 (Circle.exp t)), WithLp.ofLp (w (Circle.exp t))])) ∧
    InjOn (fun p : Circle × ℂ => K.circ 𝟎 p.1 + p.2.re • K.circFrame 𝟎 p.1 + p.2.im • w p.1)
      {p | ‖p.2‖ ≤ ε} ∧
    ∀ s : ℝ, K'.circFrame 𝟎 (Circle.exp s) = K.circFrame 𝟎 (Circle.exp (q * s)) ∧
      K'.circ 𝟎 (Circle.exp s) = K.circ 𝟎 (Circle.exp (q * s)) +
        ε • (cos s • K.circFrame 𝟎 (Circle.exp (q * s)) + sin s • w (Circle.exp (q * s)))

end FramedTangle

namespace JacobiDiagram

variable (R : Type*) [CommRing R]

/-- The circle of `D` reversed, the lift to the cover `z ↦ z⁻¹`: the foot at `t` moved to
`indexBound D - 1 - t`, with the sign `(-1)^k` of `S(C)`, `k` the number of feet.
See more: bar-natan-vassiliev-invariants, Definition 3.11.
Catalogue: qt-def-adams-operation-on-the-hopf-algebra-of-chord-jacobi-diagrams. -/
def reverseLoop (D : JacobiDiagram 𝕎 Empty) : JacobiDiagram 𝕎 Empty →₀ R :=
  (-1 : R) ^ (D.ends.filter fun e => e.isInner = false).card • transport R (fun
    | .foot j t => .foot j (D.indexBound - 1 - t)
    | e => e) D

/-- `ψ^q : D → D` on named diagrams on the circle: for `q ≠ 0` the sum of the lifts of `D` to the
`|q|`-fold connected cover of the circle (reversed for `q < 0`); `ψ^0(D)` is the empty diagram if
`D` is empty and `0` otherwise.
See more: bar-natan-vassiliev-invariants, Definition 3.11.
Catalogue: qt-def-adams-operation-on-the-hopf-algebra-of-chord-jacobi-diagrams. -/
def adamsOperation (q : ℤ) : (JacobiDiagram 𝕎 Empty →₀ R) →ₗ[R] (JacobiDiagram 𝕎 Empty →₀ R) :=
  if hq : q = 0 then Finsupp.lsingle (empty 𝕎 Empty) ∘ₗ Finsupp.lapply (empty 𝕎 Empty)
  else (if 0 < q then LinearMap.id else Finsupp.linearCombination R (reverseLoop R)) ∘ₗ
    (SkeletonCover.connected 𝕎 ⟨0, Nat.one_pos⟩ q.natAbs (Int.natAbs_pos.2 hq)).pullback R

end JacobiDiagram

/-- The `q`-th Adams operation on (virtual) characters, `(ψ^q χ)(g) = χ(g^q)`, on all functions
`G → k`; it carries the virtual characters of a compact Lie group, which make up `R(G)`, to virtual
characters (Adams).
See more: bar-natan-vassiliev-invariants, §6.3.4, unnumbered.
Catalogue: qt-def-adams-operation. -/
def Representation.adamsOperation (k : Type*) {G : Type*} [CommSemiring k] [Monoid G] (q : ℕ) :
    (G → k) →ₗ[k] (G → k) :=
  LinearMap.funLeft k k fun g => g ^ q

namespace LinearChordDiagram

/-- `D` is regular (Stoimenow): no two nested chords have adjacent left ends or adjacent right ends;
`D` has no chords `(i, l), (i + 1, l')` with `i + 1 < l' < l`, nor `(l, i), (l', i + 1)` with
`l' < l < i`.
See more: ohtsuki-problems-invariants, §2.5, Remark.
Catalogue: qt-def-xi-d-the-number-of-regular-linearized-chord-diagrams. -/
def IsRegular (D : LinearChordDiagram) : Prop :=
  ∀ i < 2 * D.degree - 1, ¬ (i + 1 < D.pair (i + 1) ∧ D.pair (i + 1) < D.pair i) ∧
    ¬ (D.pair (i + 1) < D.pair i ∧ D.pair i < i)

/-- `ξ_d`: the number of regular linearized chord diagrams of degree `d`.
See more: ohtsuki-problems-invariants, §2.5, Remark.
Catalogue: qt-def-xi-d-the-number-of-regular-linearized-chord-diagrams. -/
def regularCount (d : ℕ) : ℕ := Nat.card {D : LinearChordDiagram // D.degree = d ∧ D.IsRegular}

end LinearChordDiagram
