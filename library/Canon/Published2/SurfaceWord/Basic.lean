/-
Automorphisms of the free group of a surface with one boundary circle that fix the boundary word.
-/
import Canon.Lemmas.Links2.SurfaceWord.Basic

/-!
# Automorphisms that fix the surface word

The group of a compact oriented surface of genus `g` with one boundary circle, based on that circle,
is free on `a 0, b 0, …, a (g - 1), b (g - 1)`, two generators for every handle, and the boundary is
the surface word `⁅a 0, b 0⁆ ⋯ ⁅a (g - 1), b (g - 1)⁆`.  The automorphisms that fix this word are
the mapping classes of the surface.  They act on the group of the closed surface as well.

## Main definitions

* `Published2.SurfaceWord.stabilizer g`: the automorphisms that fix the surface word.
* `Published2.SurfaceWord.twist i`: the Dehn twist along the curve `b i`.
* `Published2.SurfaceWord.exchange i`: the exchange of two adjacent handles.
* `Published2.SurfaceWord.toClosed`: the action on the group of the closed surface.
-/

open FreeGroup (of lift)
open commutatorElement

namespace Published2.SurfaceWord

variable {g n : ℕ}

/-- The first generator of the handle `k`. -/
abbrev a (k : Fin g) : FreeGroup (Fin g ⊕ Fin g) := of (.inl k)

/-- The second generator of the handle `k`. -/
abbrev b (k : Fin g) : FreeGroup (Fin g ⊕ Fin g) := of (.inr k)

/-- The boundary of the handle `k`. -/
abbrev rim (k : Fin g) : FreeGroup (Fin g ⊕ Fin g) := ⁅a k, b k⁆

/-- The automorphisms of the free group on `a i` and `b i`, for `i < g`, that fix the surface word
`⁅a 0, b 0⁆ ⋯ ⁅a (g - 1), b (g - 1)⁆`.

See more: standard textbooks -/
def stabilizer (g : ℕ) : Subgroup (MulAut (FreeGroup (Fin g ⊕ Fin g))) :=
  MulAction.stabilizer (MulAut (FreeGroup (Fin g ⊕ Fin g))) (SurfaceGroup.relator g)

/-- An automorphism that fixes the surface word lies in the stabilizer. -/
theorem mem_stabilizer {φ : MulAut (FreeGroup (Fin g ⊕ Fin g))}
    (h : φ (SurfaceGroup.relator g) = SurfaceGroup.relator g) : φ ∈ stabilizer g :=
  h

/-- The automorphisms that fix the surface word preserve the normal subgroup that it generates. -/
theorem map_normalClosure (φ : stabilizer g) :
    (Subgroup.normalClosure {SurfaceGroup.relator g}).map (φ.1 : _ →* _) =
      Subgroup.normalClosure {SurfaceGroup.relator g} := by
  rw [Subgroup.map_normalClosure _ _ φ.1.surjective, Set.image_singleton]
  exact congrArg (fun r => Subgroup.normalClosure {r}) φ.2

/-- The automorphism that sends `a k` and `b k` to `A k` and `B k`, and whose inverse sends them to
`A' k` and `B' k`. -/
def ofImages (A B A' B' : Fin g → FreeGroup (Fin g ⊕ Fin g))
    (h : ∀ k, lift (Sum.elim A B) (A' k) = a k ∧ lift (Sum.elim A B) (B' k) = b k)
    (h' : ∀ k, lift (Sum.elim A' B') (A k) = a k ∧ lift (Sum.elim A' B') (B k) = b k)
    (hr : (List.ofFn fun k => ⁅A k, B k⁆).prod = (List.ofFn rim).prod) : stabilizer g :=
  ⟨MonoidHom.toMulEquiv (lift (Sum.elim A B)) (lift (Sum.elim A' B'))
    (FreeGroup.ext_hom _ _ fun x => by cases x <;> simp [h'])
    (FreeGroup.ext_hom _ _ fun x => by cases x <;> simp [h]),
    mem_stabilizer ((Links.SurfaceWord.lift_relator A B).trans hr)⟩

/-- The *Dehn twist* along the curve `b i`: it sends `a i` to `a i * b i` and fixes the other
generators.

See more: standard textbooks
Convention: this is the twist in the direction in which `a i` goes to `a i * b i`; the twist in the other direction is its inverse. -/
def twist (i : Fin g) : stabilizer g :=
  ofImages (fun k => if k = i then a k * b k else a k) b
    (fun k => if k = i then a k * (b k)⁻¹ else a k) b
    (fun k => by by_cases h : k = i <;> simp [h])
    (fun k => by by_cases h : k = i <;> simp [h])
    (congrArg (fun f => (List.ofFn f).prod) (funext fun k => by
      by_cases h : k = i <;> simp [h, commutatorElement_def, mul_assoc]))

/-- The *exchange* of the adjacent handles `p = i` and `q = i + 1`: with the boundary
`d = ⁅a p, b p⁆` of the first it sends `a p`, `b p` to `d * a q * d⁻¹`, `d * b q * d⁻¹` and `a q`,
`b q` to `a p`, `b p`, and fixes the other generators.

See more: standard textbooks
Convention: the handles turn around each other in the direction in which the first one is conjugated by `d`; the inverse exchanges them the other way around. -/
def exchange (i : Fin n) : stabilizer (n + 1) :=
  ofImages
    (fun k => if k = i.castSucc then rim k * a i.succ * (rim k)⁻¹ else
      if k = i.succ then a i.castSucc else a k)
    (fun k => if k = i.castSucc then rim k * b i.succ * (rim k)⁻¹ else
      if k = i.succ then b i.castSucc else b k)
    (fun k => if k = i.castSucc then a i.succ else
      if k = i.succ then (rim k)⁻¹ * a i.castSucc * rim k else a k)
    (fun k => if k = i.castSucc then b i.succ else
      if k = i.succ then (rim k)⁻¹ * b i.castSucc * rim k else b k)
    (fun k => by
      have hi := i.castSucc_lt_succ.ne'
      by_cases h : k = i.castSucc <;> by_cases h' : k = i.succ <;>
        simp [h, h', hi, commutatorElement_def, mul_assoc])
    (fun k => by
      have hi := i.castSucc_lt_succ.ne'
      by_cases h : k = i.castSucc <;> by_cases h' : k = i.succ <;>
        simp [h, h', hi, commutatorElement_def, mul_assoc])
    (Links.SurfaceWord.prod_ofFn_eq (i := i)
      (by simp [i.castSucc_lt_succ.ne', commutatorElement_def, mul_assoc])
      fun k h h' => by simp [h, h'])

/-- The action of the automorphisms that fix the surface word on the *group of the closed surface*,
which is the quotient of the free group by this word.

See more: standard textbooks -/
def toClosed (g : ℕ) : stabilizer g →* MulAut (SurfaceGroup g) where
  toFun φ := QuotientGroup.congr _ _ φ.1 (map_normalClosure φ)
  map_one' := MulEquiv.ext fun x => QuotientGroup.induction_on x fun _ => rfl
  map_mul' _ _ := MulEquiv.ext fun x => QuotientGroup.induction_on x fun _ => rfl

end Published2.SurfaceWord
