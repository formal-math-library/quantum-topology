import Canon.Topology.Knot.Khovanov.SkewCube
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-!
# The complex of a skew cube

A skew cube is flattened into a cochain complex: the objects at the subsets with `n` elements are
added up in degree `n`, and the structure maps are added up to the differential, which squares to
zero because the squares of the cube anticommute.

## Main definitions

* `CategoryTheory.SkewCube.edge V a L L'`: the structure map of `V` from `L` to `L'` along `a`, or
  zero.
* `CategoryTheory.SkewCube.complexX V n`: the direct sum of the objects of `V` at the subsets with
  `n` elements.
* `CategoryTheory.SkewCube.complex V`: the complex `C(V)`.
-/

noncomputable section

open CategoryTheory Limits

universe v w

namespace CategoryTheory

namespace SkewCube

variable {I : Type} [DecidableEq I] [Fintype I] {B : Type v} [Category.{w} B] [Preadditive B]
  [HasFiniteBiproducts B] (V : SkewCube I B)

/-- The part at `a` of the component, from the object at `L` to the object at `L'`, of the
differential of the complex of a skew cube `V`: the structure map `ξ_a(L) : V(L) ⟶ V(La)` when `a`
is outside `L` and `L'` is `La`, and zero otherwise.  For given `L` and `L'` at most one `a` gives
a map that is not zero, so that the sum over `a` is the component of the differential.

Convention: the element `a` is an argument, and the component of the differential from `V(L)` to `V(L')` is the sum of these maps over all `a`; `La` is `insert a L`, and `V(La)` is identified with `V(L')` along the equality of the two sets. -/
def edge (a : I) (L L' : Finset I) : V.obj L ⟶ V.obj L' :=
  if h : a ∉ L ∧ insert a L = L' then V.map L a h.1 ≫ eqToHom (congrArg V.obj h.2) else 0

/-- The object in degree `n` of the complex of a skew `I`-cube `V`, for a finite set `I`: the
direct sum of the objects `V(L)` over the subsets `L` of `I` with `n` elements.  It is zero for
`n < 0` and for `n` above the number of elements of `I`.

Convention: the category is asked to be preadditive with finite direct sums, which an abelian category is; the direct sum is the chosen biproduct `⨁`; the subsets are counted by `Finset.card` cast to `ℤ`. -/
abbrev complexX (n : ℤ) : B := ⨁ fun L : {L : Finset I // (L.card : ℤ) = n} => V.obj L.1

/-- The differential of the complex of a skew cube, from degree `n` to degree `n + 1`: the map of
direct sums whose component from `V(L)` to `V(L')` is the sum of the maps `edge a L L'` over the
elements `a` of `I`. -/
def complexD (n : ℤ) : V.complexX n ⟶ V.complexX (n + 1) :=
  biproduct.matrix fun L L' => ∑ a, V.edge a L.1 L'.1

/-- The complex `C(V)` of a skew `I`-cube `V`, for a finite set `I`.  Its object in degree `n` is
the direct sum of the objects `V(L)` over the subsets `L` of `I` with `n` elements.  Its
differential from degree `n` to degree `n + 1` sends the summand `V(L)` to the sum, over the
elements `a` outside `L`, of the structure maps `ξ_a(L) : V(L) ⟶ V(La)`, the `a`-th term lying in
the summand `V(La)`: its component from `V(L)` to `V(L')` is `ξ_a(L)` if `L'` is `La`, and zero
otherwise.  The differential squares to zero because the squares of `V` anticommute.

Convention: a cochain complex indexed by the integers; the category is asked to be preadditive with finite direct sums, which an abelian category is, and the direct sums are the chosen biproducts `⨁`; the finite set `I` is a type with finitely many elements. -/
def complex : CochainComplex B ℤ :=
  CochainComplex.of V.complexX V.complexD fun n => by
    have e0 : ∀ a L L', ¬(a ∉ L ∧ insert a L = L') → V.edge a L L' = 0 :=
      fun a L L' h => by rw [edge, dif_neg h]
    have e1 : ∀ a L (ha : a ∉ L), V.edge a L (insert a L) = V.map L a ha :=
      fun a L ha => by
        rw [edge, dif_pos (show a ∉ L ∧ insert a L = insert a L from ⟨ha, rfl⟩), eqToHom_refl,
          Category.comp_id]
    refine biproduct.hom_ext' _ _ fun ⟨L, hL⟩ => biproduct.hom_ext _ _ fun ⟨L'', hL''⟩ => ?_
    simp only [complexD, Category.assoc, biproduct.matrix_π, biproduct.ι_matrix_assoc,
      biproduct.lift_desc, comp_zero, zero_comp, Preadditive.sum_comp, Preadditive.comp_sum]
    have collapse : ∀ a b, ∑ L' : {L' : Finset I // (L'.card : ℤ) = n + 1},
        V.edge a L L'.1 ≫ V.edge b L'.1 L'' = if h : a ∉ L ∧ b ∉ insert a L ∧
          insert b (insert a L) = L'' then V.map L a h.1 ≫ V.map _ b h.2.1 ≫
            eqToHom (congrArg V.obj h.2.2) else 0 := by
      intro a b
      by_cases ha : a ∉ L
      · rw [Finset.sum_eq_single_of_mem (⟨insert a L, by
          rw [Finset.card_insert_of_notMem ha, Nat.cast_succ, hL]⟩ :
            {L' : Finset I // (L'.card : ℤ) = n + 1}) (Finset.mem_univ _)]
        · show V.edge a L (insert a L) ≫ V.edge b (insert a L) L'' = _
          rw [e1 a L ha, edge]
          by_cases hb : b ∉ insert a L ∧ insert b (insert a L) = L''
          · rw [dif_pos hb, dif_pos (show a ∉ L ∧ b ∉ insert a L ∧ insert b (insert a L) = L''
              from ⟨ha, hb⟩)]
          · rw [dif_neg hb, dif_neg (show ¬(a ∉ L ∧ b ∉ insert a L ∧
              insert b (insert a L) = L'') from fun h => hb h.2), comp_zero]
        · rintro ⟨L', hL'⟩ _ hne
          rw [e0 a L L' (fun h => hne (Subtype.ext h.2.symm)), zero_comp]
      · rw [dif_neg (show ¬(a ∉ L ∧ b ∉ insert a L ∧ insert b (insert a L) = L'')
          from fun h => ha h.1)]
        exact Finset.sum_eq_zero fun L' _ => by rw [e0 a L _ (fun h => ha h.1), zero_comp]
    have hsw : ∀ a b, (a ∉ L ∧ b ∉ insert a L ∧ insert b (insert a L) = L'') →
        (b ∉ L ∧ a ∉ insert b L ∧ insert a (insert b L) = L'') := by
      rintro a b ⟨ha, hb, h⟩
      simp only [Finset.mem_insert, not_or] at hb ⊢
      exact ⟨hb.2, ⟨fun e => hb.1 e.symm, ha⟩, (Finset.insert_comm a b L).trans h⟩
    simp only [Finset.sum_comm (s := Finset.univ (α := {L' : Finset I // (L'.card : ℤ) = n + 1})),
      collapse]
    rw [← Finset.sum_product']
    refine Finset.sum_ninvolution _root_.Prod.swap (fun p => ?_) (fun p hp h => ?_)
      (fun p => by simp only [Finset.univ_product_univ, Finset.mem_univ]) _root_.Prod.swap_swap
    · by_cases h : p.1 ∉ L ∧ p.2 ∉ insert p.1 L ∧ insert p.2 (insert p.1 L) = L''
      · have h' := hsw _ _ h
        simp only [_root_.Prod.fst_swap, _root_.Prod.snd_swap]
        rw [dif_pos h, dif_pos h']
        have := congrArg (· ≫ eqToHom (congrArg V.obj h.2.2))
          (V.anticomm L p.1 p.2 h.1 h'.1 h.2.1 h'.2.1)
        rw [add_comm]
        simpa only [Preadditive.add_comp, Category.assoc, eqToHom_trans, zero_comp] using this
      · simp only [_root_.Prod.fst_swap, _root_.Prod.snd_swap]
        rw [dif_neg h, dif_neg (fun h' => h (hsw _ _ h')), add_zero]
    · obtain ⟨a, b⟩ := p
      obtain rfl : a = b := (Prod.ext_iff.1 h).1.symm
      exact hp (dif_neg (show ¬(a ∉ L ∧ a ∉ insert a L ∧ insert a (insert a L) = L'') from
        fun h => h.2.1 (Finset.mem_insert_self a L)))

end SkewCube

end CategoryTheory
