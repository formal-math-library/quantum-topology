/-
The words that describe a handlebody of a Heegaard splitting, after a stabilisation of the splitting
and after a Dehn twist about a separating curve.
-/
import Canon.Published2.SurfaceGroup.Handles

/-!
# Moves on the words of a handlebody

Let a closed oriented surface of genus `g` with standard generators `a i`, `b i` of its fundamental
group bound a handlebody.  The fundamental group of the handlebody is free, and the inclusion of the
surface is described by the words `α i` and `β i` that are the images of the standard generators.
The two handlebodies of a Heegaard splitting together give two such pairs of families of words.

## Main definitions

* `Published2.Casson.stabilise α β`: the words of a handlebody after a stabilisation of the
  Heegaard splitting.
* `Published2.Casson.separatingTwist h k α β`: the words of a handlebody that is glued on anew after
  `k` Dehn twists about the curve that separates the first `h` handles of the surface.
-/

namespace Published2.Casson

/-- The words of a handlebody after a **stabilisation** of the Heegaard splitting.  Before, the
standard generators of the surface have the images `α i` and `β i` in the free group of the
handlebody.  A stabilisation attaches a solid torus to the handlebody: its group gets one more free
generator, and the surface one more pair of standard generators, of which the first goes to the new
free generator and the second, which bounds a disc, to `1`.

See more: abouzaid-manolescu-sheaf-theoretic-model p.32
See more: abouzaid-manolescu-sheaf-theoretic-model p.33
See more: standard notion (W. Jaco, Heegaard splittings and splitting homomorphisms, 1969)
Convention: the new pair is the last one; in the other handlebody of the splitting the two new curves change their roles, so that its words are those of `stabilise β α` in the opposite order. -/
def stabilise {g : ℕ} (α β : Fin g → FreeGroup (Fin g)) :
    (Fin (g + 1) → FreeGroup (Fin (g + 1))) × (Fin (g + 1) → FreeGroup (Fin (g + 1))) :=
  (Fin.snoc (fun i => FreeGroup.map Fin.castSucc (α i)) (FreeGroup.of (Fin.last g)),
    Fin.snoc (fun i => FreeGroup.map Fin.castSucc (β i)) 1)

/-- The images of the standard generators of a surface under a homomorphism to a group, such as that
of a handlebody, **after `k` Dehn twists about a separating curve**.  Before, the images are `α i`
and `β i`.  The curve is the one that separates the first `h` handles from the others, and its image
is `c = ⁅α 0, β 0⁆ ⋯ ⁅α (h - 1), β (h - 1)⁆`.  The twists conjugate the generators of the first `h`
handles by `c ^ k` and fix the others.

See more: standard textbooks
Convention: the sign of `k` gives the direction of the twists; the base point lies on the side of the other handles. -/
def separatingTwist {G : Type*} [Group G] {g : ℕ} (h : ℕ) (k : ℤ) (α β : Fin g → G) :
    (Fin g → G) × (Fin g → G) :=
  let c := FreeGroup.lift (Sum.elim α β) (SurfaceGroup.separatingWord g h)
  (fun i => if i < h then c ^ k * α i * (c ^ k)⁻¹ else α i,
    fun i => if i < h then c ^ k * β i * (c ^ k)⁻¹ else β i)

end Published2.Casson
