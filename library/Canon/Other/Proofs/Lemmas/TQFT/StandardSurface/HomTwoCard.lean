import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification

/-!
# The genus of a closed surface from its homomorphisms to `ℤ/2`

The standard surface of genus `g` has `2 ^ (2 g)` homomorphisms to `ℤ/2`, as these may be
prescribed freely on the standard loops. So this number determines the genus and the Euler
characteristic of a closed connected oriented surface.

## Main results

* `Canon.StandardSurface.homTwoCard_surface`: the standard surface;
* `Canon.ClosedOrientedManifold.exists_diffeomorph_of_homTwoCard`: the surface of this genus;
* `Canon.ClosedOrientedManifold.hasEulerChar_of_homTwoCard`: its Euler characteristic.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

namespace StandardSurface

open HandlebodyProfile

variable {g : ℕ}

/-- The standard surface of genus `g` has `2 ^ (2 * g)` homomorphisms to `ℤ/2`. -/
theorem homTwoCard_surface (g : ℕ) : homTwoCard (Surface g) = 2 ^ (2 * g) := by
  let G := Multiplicative (ZMod 2)
  let res : (FundamentalGroup (Surface g) (base g) →* G) → (Fin g → G) × (Fin g → G) := fun f =>
    (fun k => f ((loops g).x k), fun k => f ((loops g).s k))
  have hinj : Function.Injective res := fun f f' h => commHom_ext
    (fun k hk => congrFun (congrArg Prod.fst h) ⟨k, hk⟩)
    (fun k hk => congrFun (congrArg Prod.snd h) ⟨k, hk⟩)
  have hsurj : Function.Surjective res := fun ⟨X, Y⟩ => by
    obtain ⟨f, hf⟩ := exists_commHom (g := g) (fun k => if h : k < g then X ⟨k, h⟩ else 1)
      fun k => if h : k < g then Y ⟨k, h⟩ else 1
    exact ⟨f, Prod.ext (funext fun k => (hf k k.2).1.trans (dif_pos k.2))
      (funext fun k => (hf k k.2).2.trans (dif_pos k.2))⟩
  rw [homTwoCard_eq (base g), Nat.card_congr (Equiv.ofBijective res ⟨hinj, hsurj⟩), Nat.card_prod,
    Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := G), Fintype.card_multiplicative,
    ZMod.card, two_mul, pow_add]

end StandardSurface

namespace ClosedOrientedManifold

variable {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier] {g : ℕ}

/-- A closed connected oriented surface with `2 ^ (2 * g)` homomorphisms to `ℤ/2` is the standard
surface of genus `g`. -/
theorem exists_diffeomorph_of_homTwoCard (hS : homTwoCard S.carrier = 2 ^ (2 * g)) :
    ∃ e : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (StandardCollar.surface g).carrier,
      IsOrientationPreserving S.orientation (StandardCollar.orientation g) e := by
  obtain ⟨n, e, he⟩ := StandardSurface.exists_diffeomorph_standardSurface S
  obtain rfl : n = g := by
    have h : homTwoCard S.carrier = 2 ^ (2 * n) :=
      (homTwoCard_congr e.toHomeomorph).trans (StandardSurface.homTwoCard_surface n)
    have := Nat.pow_right_injective le_rfl (h.symm.trans hS)
    omega
  exact ⟨e, he⟩

/-- Such a surface has Euler characteristic `2 - 2 g`. -/
theorem hasEulerChar_of_homTwoCard (hS : homTwoCard S.carrier = 2 ^ (2 * g)) :
    HasEulerChar S.carrier (2 - 2 * (g : ℤ)) := by
  obtain ⟨e, -⟩ := exists_diffeomorph_of_homTwoCard hS
  exact (StandardSurface.hasEulerChar_surface g).of_homeomorph e.toHomeomorph.symm

end ClosedOrientedManifold

end Canon

end
