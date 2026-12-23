import Canon.Published2.Paragroup.SectorProduct

/-!
# Tests of the amplified endomorphisms of products of connections

The isomorphisms are unitary: their inverses are the adjoint matrices.  Their entries are zero or
projections onto the strings from a vertex.
-/

namespace Published2.Paragroup.BiunitaryConnection.SectorProductSanity

variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W] [DecidableEq U] [DecidableEq V]
  [DecidableEq W] [Nonempty U] [Nonempty V] [Nonempty W]
  {K : WeightedGraph U} {L : WeightedGraph V} {M : WeightedGraph W}

/-! ### Products -/

/-- The sector of a product of connections between any graphs is the sector of the first one,
followed by that of the second one in every entry. -/
theorem sector_product (α : BiunitaryConnection K L) (β : BiunitaryConnection L M)
    (x : (K.strings K.even).Alg) (r r' : (α.product β).SectorIndex) :
    (α.product β).sector x r r' =
      β.sector (α.sector x (upperIndex α β r) (upperIndex α β r')) (lowerIndex α β r)
        (lowerIndex α β r') :=
  BiunitaryConnection.sector_product α β x r r'

/-- The entry of the isomorphism at a vertical edge of the product and its two parts is the
projection onto the strings from its lower end. -/
theorem productIso_hom_self (α β : BiunitaryConnection K K) (r : (α.product β).SectorIndex) :
    (productIso α β).hom.1 r (upperIndex α β r, lowerIndex α β r) =
      (K.strings K.even).ofLevel 0 ((K.strings K.even).startProj 0 r.1) :=
  (BiunitaryConnection.sector_product α β 1 r r).symm.trans ((α.product β).sector_one_self r)

/-- The other entries of the isomorphism are zero. -/
theorem productIso_hom_of_ne (α β : BiunitaryConnection K K) (r : (α.product β).SectorIndex)
    (s : α.SectorIndex) (u : β.SectorIndex) (h : (upperIndex α β r, lowerIndex α β r) ≠ (s, u)) :
    (productIso α β).hom.1 r (s, u) = 0 := by
  by_cases hs : s.1 = u.2.1
  · obtain ⟨r', hr⟩ := exists_upperIndex_lowerIndex α β hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
    exact (BiunitaryConnection.sector_product α β 1 r r').symm.trans
      ((α.product β).sector_one_of_ne fun h1 => h (h1 ▸ rfl))
  · exact sector_sector_eq_zero α β 1 (upperIndex α β r) s (lowerIndex α β r) u (Or.inr hs)

/-- The isomorphism is unitary. -/
theorem productIso_inv (α β : BiunitaryConnection K K) (p : α.SectorIndex × β.SectorIndex)
    (r : (α.product β).SectorIndex) :
    (productIso α β).inv.1 p r = star ((productIso α β).hom.1 r p) := by
  have h : star (β.sector (α.sector 1 (upperIndex α β r) p.1) (lowerIndex α β r) p.2) =
      β.sector (α.sector 1 p.1 (upperIndex α β r)) p.2 (lowerIndex α β r) := by
    rw [← Matrix.star_apply, ← star_sector, ← Matrix.star_apply, ← star_sector, star_one]
  exact h.symm

/-! ### The unit -/

/-- The sector of the identity connection cuts a string down to the strings that start at the lower
end of the first vertical edge and end at that of the second one. -/
theorem sector_one (x : (K.strings K.even).Alg) (s t : (one K).SectorIndex) :
    (one K).sector x s t = (K.strings K.even).ofLevel 0 ((K.strings K.even).startProj 0 s.1) * x *
      (K.strings K.even).ofLevel 0 ((K.strings K.even).startProj 0 t.1) :=
  BiunitaryConnection.sector_one K x s t

/-- The entries of the isomorphism add up to one. -/
theorem sum_unitIso_hom : ∑ s : (one K).SectorIndex, (unitIso K).hom.1 s () = 1 :=
  sum_startProj K

theorem unitIso_inv (s : (one K).SectorIndex) :
    (unitIso K).inv.1 () s = star ((unitIso K).hom.1 s ()) :=
  ((map_star ((K.strings K.even).ofLevel 0) _).symm.trans
    (congrArg _ ((K.strings K.even).star_startProj 0 s.1))).symm

end Published2.Paragroup.BiunitaryConnection.SectorProductSanity
