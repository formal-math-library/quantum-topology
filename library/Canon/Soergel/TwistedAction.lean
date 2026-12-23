import Canon.Lemmas.Braid.Geometric
import Canon.Lemmas.Soergel.TwistedTensor

/-!
# Twisted actions of dot-sliding homotopies on Rouquier complexes

For a permutation `σ` of the variables, a twisted action on a complex of graded bimodules consists
of homotopies `ξ i` between the left action of `x i` and the right action of `x (σ i)`, and of
higher homotopies `u k` (Gorsky, Hogancamp and Mellit). Such actions exist on the complexes of
crossings, with `u k = 0`, and pass to tensor products over the polynomial ring; this gives the
action on the Rouquier complex of a braid word from which the y-ification and the tautological
classes are built.

## Main definitions

* `Soergel.TwistedAction M σ N`: a twisted action on the complex `M` with `u k` for `1 ≤ k ≤ N`.
* `Soergel.TwistedAction.tensor`: the tensor product of twisted actions.
* `Soergel.rouquierAction k n w`: the action on the Rouquier complex of the word `w`, twisted by
  the permutation `Braid.strandPerm w`.
-/

open TensorProduct

noncomputable section

namespace Soergel

variable {k : Type} [CommRing k] {n : ℕ}

/-- A module over the twisted dot-sliding algebra `A_w` of Gorsky, Hogancamp and Mellit whose
underlying complex of graded bimodules is `M`, where `σ` is the inverse of `w` and `N` bounds the
index of the higher homotopies: symmetric polynomials act alike from both sides, and there are
operators `ξ i` and, for `1 ≤ k ≤ N`, `u k` that commute with both actions of the variables, with
the `ξ i` anticommuting and squaring to zero and the `u k` commuting with each other and with the
`ξ i`, such that `d ξ i + ξ i d = x i - x' (σ i)` and
`d (u k) - (u k) d = ∑ i, hTwo k (x i) (x' (σ i)) * ξ i`, with `x` and `x'` the left and right
actions. The operator `ξ i` raises the internal degree by `2` and lowers the homological degree by
`1`, the operator `u k` raises the internal degree by `2 k` and lowers the homological degree by
`2`. For `k` outside the range `u k = 0`.

See more: ghm-tautological-classes-symmetry p.19
See more: ghm-tautological-classes-symmetry p.22
Convention: the source's `A_w` is `N = n`; the default `N = ⊤` has `u k` for all `k ≥ 1`, as the operators `F k` need (p.5, p.32); `σ` is the inverse of `w`; the differential raises the homological degree, the negative of the source's; any coefficient ring. -/
structure TwistedAction (M : BimoduleComplex k n) (σ : Equiv.Perm (Fin n)) (N : ℕ∞ := ⊤) where
  /-- The dot-sliding homotopies. -/
  ξ : Fin n → Module.End k M.carrier
  /-- The higher homotopies. -/
  u : ℕ → Module.End k M.carrier
  isTwistedAction : IsTwistedAction σ M.xl M.xr M.d ξ u (fun _ => ⊤) N
  hasBidegree_ξ : ∀ i, M.HasBidegree (ξ i) 2 (-1)
  hasBidegree_u : ∀ l : ℕ, M.HasBidegree (u l) (2 * l) (-2)

namespace TwistedAction

/-- Symmetric polynomials act alike from both sides, by the relations of the base ring. -/
theorem lact_eq_ract {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)} {N : ℕ∞}
    (T : TwistedAction M σ N) (f : MvPolynomial (Fin n) k) (hf : f.IsSymmetric) :
    BimoduleComplex.lact M f = BimoduleComplex.ract M f :=
  BimoduleComplex.lact_eq_ract_of_map_symmetric T.isTwistedAction.map_symmetric f hf

/-- A twisted action for a permutation is one for an equal permutation. -/
def cast {M : BimoduleComplex k n} {σ τ : Equiv.Perm (Fin n)} {N : ℕ∞} (T : TwistedAction M σ N)
    (h : σ = τ) : TwistedAction M τ N where
  ξ := T.ξ
  u := T.u
  isTwistedAction := h ▸ T.isTwistedAction
  hasBidegree_ξ := T.hasBidegree_ξ
  hasBidegree_u := T.hasBidegree_u

/-- The polynomial ring with all homotopies zero: the action twisted by the identity. -/
def regular (k : Type) [CommRing k] (n : ℕ) : TwistedAction (Soergel.regular k n) 1 where
  ξ _ := 0
  u _ := 0
  isTwistedAction :=
    { map_symmetric := map_symmetric_of_perm 1 fun _ => rfl
      x_x := fun i j => (Soergel.regular k n).xl_comm i j
      y_y := fun i j => (Soergel.regular k n).xr_comm i j
      x_y := fun i j => (Soergel.regular k n).xl_xr_comm i j
      x_d := fun i => ((Soergel.regular k n).d_xl i).symm
      y_d := fun i => ((Soergel.regular k n).d_xr i).symm
      x_ξ := fun _ _ => Commute.zero_right _
      y_ξ := fun _ _ => Commute.zero_right _
      x_u := fun _ _ => Commute.zero_right _
      y_u := fun _ _ => Commute.zero_right _
      u_u := fun _ _ => Commute.zero_right _
      u_ξ := fun _ _ => Commute.zero_right _
      d_d := (Soergel.regular k n).d_comp_d
      ξ_sq := fun _ => mul_zero _
      ξ_ξ := fun _ _ => by simp
      d_ξ := fun i => by
        rw [mul_zero, zero_mul, add_zero, Equiv.Perm.one_apply]
        exact (sub_self _).symm
      u_zero := rfl
      u_eq_zero := fun _ _ => rfl
      x_deg := fun _ => trivial
      y_deg := fun _ => trivial
      d_deg := trivial
      ξ_deg := fun _ => trivial
      u_deg := fun _ => trivial
      d_u := fun l _ => by simp }
  hasBidegree_ξ _ := BimoduleComplex.hasBidegree_zero
  hasBidegree_u _ := BimoduleComplex.hasBidegree_zero

/-- The action on the tensor product over the polynomial ring of two twisted actions: with `x'`
the middle variables and `x''` the right ones, `ξ i` is `ξ i ⊗ 1 + 1 ⊗ η (σ i)`, and, up to the
bound `b` of the two factors, `u l` is
`u l ⊗ 1 + 1 ⊗ v l + ∑ i, hThree l (x i) (x' (σ i)) (x'' (τ (σ i))) * (ξ i ⊗ η (σ i))`. It is
twisted by the composite `τ * σ` and has the same bound, so modules over the source's algebras,
`b = n`, give such a module. An odd operator on the second factor is preceded by the sign of the
homological degree of the first factor; `hThree l` has degree `l - 2` and vanishes for `l ≤ 1`.

See more: ghm-tautological-classes-symmetry p.22
See more: ghm-tautological-classes-symmetry p.23
Convention: an odd operator on the second factor takes the Koszul sign of the degree of the first; `σ`, `τ` invert the source's permutations, so the composite is `τ * σ`; the product is that of the given bracketing, coassociativity holding only up to homotopy. -/
def tensor {M N : BimoduleComplex k n} {σ τ : Equiv.Perm (Fin n)} {b : ℕ∞}
    (S : TwistedAction M σ b) (T : TwistedAction N τ b) :
    TwistedAction (M.tensor N) (τ * σ) b where
  ξ := BimoduleComplex.tensorHomotopy S.isTwistedAction T.isTwistedAction
  u l := if (l : ℕ∞) ≤ b then
      BimoduleComplex.tensorHigher S.isTwistedAction T.isTwistedAction l else 0
  isTwistedAction := BimoduleComplex.isTwistedAction_tensor S.isTwistedAction T.isTwistedAction
    S.hasBidegree_ξ S.hasBidegree_u
  hasBidegree_ξ := BimoduleComplex.hasBidegree_tensorHomotopy S.isTwistedAction T.isTwistedAction
    S.hasBidegree_ξ T.hasBidegree_ξ
  hasBidegree_u l := by
    split_ifs
    exacts [BimoduleComplex.hasBidegree_tensorHigher S.isTwistedAction T.isTwistedAction
      S.hasBidegree_ξ S.hasBidegree_u T.hasBidegree_ξ T.hasBidegree_u l,
      BimoduleComplex.hasBidegree_zero]

/-- Up to the bound the higher homotopies of a tensor product are those of the coproduct. -/
theorem tensor_u {M N : BimoduleComplex k n} {σ τ : Equiv.Perm (Fin n)} {b : ℕ∞}
    (S : TwistedAction M σ b) (T : TwistedAction N τ b) {l : ℕ} (hl : (l : ℕ∞) ≤ b) :
    (S.tensor T).u l = BimoduleComplex.tensorHigher S.isTwistedAction T.isTwistedAction l :=
  if_pos hl

/-- The action on a two-term complex with zero internal differentials given by a map back whose
two composites with the differential are `x lo - x' hi`: the map acts as `ξ` of the lower strand
of the transposition `i`, its negative as `ξ` of the upper strand. -/
def ofCone (i : Fin (n - 1)) (A B : BimoduleComplex k n) (φ : A.carrier →ₗ[k] B.carrier)
    (hφ : A.IsHom B 1 φ) (hd : B.d ∘ₗ φ + φ ∘ₗ A.d = 0) (ψ : B.carrier →ₗ[k] A.carrier)
    (hA : A.d = 0) (hB : B.d = 0)
    (hl : ∀ j, ψ ∘ₗ B.xl j = A.xl j ∘ₗ ψ) (hr : ∀ j, ψ ∘ₗ B.xr j = A.xr j ∘ₗ ψ)
    (hlr : ∀ j, ψ ∘ₗ B.xl j = ψ ∘ₗ B.xr j)
    (hψφ : ψ ∘ₗ φ = A.xl (lo n i) - A.xr (hi n i))
    (hφψ : φ ∘ₗ ψ = B.xl (lo n i) - B.xr (hi n i))
    (hAo : ∀ j, j ≠ lo n i → j ≠ hi n i → A.xl j = A.xr j)
    (hBo : ∀ j, j ≠ lo n i → j ≠ hi n i → B.xl j = B.xr j)
    (hAs : A.xl (lo n i) + A.xl (hi n i) = A.xr (lo n i) + A.xr (hi n i))
    (hBs : B.xl (lo n i) + B.xl (hi n i) = B.xr (lo n i) + B.xr (hi n i))
    (hψ : ∀ a b m, m ∈ B.piece a b → ψ m ∈ A.piece (a + 2) (b + -1)) :
    TwistedAction (BimoduleComplex.cone A B φ hφ hd) (Braid.BraidGroup.adjSwap n i) where
  ξ j := BimoduleComplex.crossingCoeff i j • BimoduleComplex.coneBack A B φ hφ hd ψ
  u _ := 0
  isTwistedAction :=
    BimoduleComplex.isTwistedAction_coneBack i ψ hA hB hl hr hlr hψφ hφψ hAo hBo hAs hBs
  hasBidegree_ξ _ :=
    (show (BimoduleComplex.cone A B φ hφ hd).HasBidegree
        (BimoduleComplex.coneBack A B φ hφ hd ψ) 2 (-1) from
      fun a b m hm => ⟨hψ a b m.2 hm.2, zero_mem _⟩).zsmul _
  hasBidegree_u _ := BimoduleComplex.hasBidegree_zero

variable (k n) (i : Fin (n - 1))

/-- The action on the complex `B_i → R(1)` of a positive crossing: `ξ` of the lower strand is the
map `R → B_i` sending `1` to `x_lo ⊗ 1 - 1 ⊗ x_hi`, `ξ` of the upper strand is its negative, and
all the other operators are zero. -/
def positive : TwistedAction (positiveEH k n i) (Braid.BraidGroup.adjSwap n i) :=
  ofCone i (soergel k n i) ((Soergel.regular k n).shift (-1) 1) (mulMap k n i) _ _ (unitMap k n i)
    rfl (BimoduleComplex.shift_d_eq_zero _ _ _ rfl) (unitMap_comp_xl k n i)
    (unitMap_comp_xr k n i) (fun _ => rfl)
    (LinearMap.ext fun t => (unitMap_mulMap k n i t).trans
      (soergel_xl_sub_xr_apply k n i t).symm)
    (LinearMap.ext fun f : MvPolynomial (Fin n) k =>
      (mulMap_unitMap k n i f).trans (sub_mul _ _ f))
    (fun _ h1 h2 => soergel_xl_eq_xr k n i h1 h2) (fun _ _ _ => rfl)
    (soergel_xl_add_eq_xr_add k n i) rfl
    (fun a b m hm => by
      have h := unitMap_mem k n i _ _ m hm
      rwa [show a - -1 + 1 = a + 2 by ring, sub_eq_add_neg b 1] at h)

/-- The action on the complex `R(-1) → B_i` of a negative crossing: `ξ` of the lower strand is
the multiplication `B_i → R`, `ξ` of the upper strand is its negative, and all the other
operators are zero. -/
def negative : TwistedAction (negativeEH k n i) (Braid.BraidGroup.adjSwap n i) :=
  ofCone i ((Soergel.regular k n).shift 1 (-1)) (soergel k n i) (unitMap k n i) _ _ (mulMap k n i)
    (BimoduleComplex.shift_d_eq_zero _ _ _ rfl) rfl (mulMap_comp_xl k n i) (mulMap_comp_xr k n i)
    (fun j => (mulMap_comp_xl k n i j).trans (mulMap_comp_xr k n i j).symm)
    (LinearMap.ext fun f : MvPolynomial (Fin n) k =>
      (mulMap_unitMap k n i f).trans (sub_mul _ _ f))
    (LinearMap.ext fun t => (unitMap_mulMap k n i t).trans
      (soergel_xl_sub_xr_apply k n i t).symm)
    (fun _ _ _ => rfl) (fun _ h1 h2 => soergel_xl_eq_xr k n i h1 h2)
    rfl (soergel_xl_add_eq_xr_add k n i)
    (fun a b m hm => by
      have h := mulMap_mem k n i _ _ m hm
      change _ ∈ (Soergel.regular k n).piece (a + 2 - 1) (b + -1 - -1)
      rwa [show a + 2 - 1 = a + 1 by ring, show b + -1 - -1 = b by ring])

/-- The action on the complex of one letter of a braid word. -/
def letter : ∀ a : Fin (n - 1) × Bool,
    TwistedAction (if a.2 then positiveEH k n a.1 else negativeEH k n a.1)
      (Braid.BraidGroup.adjSwap n a.1)
  | (i, true) => positive k n i
  | (i, false) => negative k n i

end TwistedAction

/-- The action on the Rouquier complex of a braid word obtained from the actions of its letters
by `Soergel.TwistedAction.tensor`, twisted by the permutation that the strands undergo from the
first letter to the last. -/
def TwistedAction.word (k : Type) [CommRing k] (n : ℕ) : ∀ w : List (Fin (n - 1) × Bool),
    TwistedAction (rouquierEH k n w) (Braid.strandPerm w)
  | [] => TwistedAction.regular k n
  | a :: w => (TwistedAction.letter k n a).tensor (TwistedAction.word k n w)

/-- The action of the twisted dot-sliding algebra on the Rouquier complex of a braid word: on the
complex of each crossing `ξ` is the map back with opposite signs on the two strands and `u`
vanishes, and the letters are combined by `Soergel.TwistedAction.tensor`. It is twisted by the
inverse of the permutation of the braid, so that `d ξ i + ξ i d = x i - x' (w⁻¹ i)` for the
permutation `w` of the braid. It is invariant under the braid relations up to weak equivalence:
words of one braid have weakly equivalent actions, and so has every other action on such a complex
(`Soergel.weaklyEquivalent_rouquierAction_of_mk_eq`).

See more: ghm-tautological-classes-symmetry p.24
See more: ghm-tautological-classes-symmetry p.23
Convention: `u k` for every `k ≥ 1`, by the source's formulas (`k ≤ n`: the action of `A_w`); the object is the word's representative, as `rouquierEH` is of a braid's complex, unique for the braid up to weak equivalence; products are bracketed from the right, with Elias–Hogancamp crossing complexes. -/
def rouquierAction (k : Type) [CommRing k] (n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    TwistedAction (rouquierEH k n w)
      (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹ :=
  (TwistedAction.word k n w).cast (Braid.strandPerm_eq_toPerm_inv w)

end Soergel
