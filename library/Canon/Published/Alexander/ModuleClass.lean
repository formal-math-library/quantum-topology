import Canon.Alexander.Module

/-!
# Classes in the Alexander module

Let `φ : G → ℤ` be a surjective homomorphism of groups. The Alexander module of `(G, φ)` is the
abelianised kernel of `φ`. This file defines the class in it of an element of the kernel.

## Main definitions

* `Published.Alexander.Module.mk φ hφ`: the homomorphism from the kernel of `φ`, written additively,
  to the Alexander module that sends an element to its class.
-/

namespace Published.Alexander.Module

variable {G : Type*} [Group G]

/-- The class in the Alexander module of an element of the kernel of `φ`: the projection of the
kernel onto its abelianisation, both written additively.

See more: friedl-vidussi-survey-twisted-alexander p.14 -/
noncomputable def mk (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ) :
    Additive φ.ker →+ Alexander.Module φ hφ :=
  (MonoidHom.toAdditive Abelianization.of : Additive φ.ker →+ Additive (Abelianization φ.ker))

end Published.Alexander.Module
