import Canon.Published3.Hopf.SplitExtension

/-!
# The group algebra of a split extension: values and examples
-/

namespace Published3

open MonoidAlgebra

variable {k N Q G D : Type} [CommRing k] [Group N] [Group Q] [Group G] [Group D]

/-- The three parts of the smash product of a split extension, on group elements. -/
theorem ofSplit_values (φ : Q →* MulAut N) (i : N →* G) (s : Q →* G)
    (h : ∀ q n, s q * i n = i (φ q n) * s q)
    (hb : Function.Bijective fun p : Q × N => i p.2 * s p.1) (q : Q) (n : N) :
    (SmashProduct.ofSplit k φ i s h hb).action q (of k N n) = of k N (φ q n) ∧
      (SmashProduct.ofSplit k φ i s h hb).incl (of k N n) = of k G (i n) ∧
      ((SmashProduct.ofSplit k φ i s h hb).elt q : k[G]) = of k G (s q) :=
  ⟨mapDomainBialgHom_single _ _ _, mapDomainBialgHom_single _ _ _, rfl⟩

/-- In a direct product, the action is trivial. -/
theorem prod_values (q : Q) (n : N) :
    (SmashProduct.prod k (N := N) (Q := Q)).action q (of k N n) = of k N n ∧
      (SmashProduct.prod k (N := N) (Q := Q)).incl (of k N n) = of k (N × Q) (n, 1) ∧
      ((SmashProduct.prod k (N := N) (Q := Q)).elt q : k[N × Q]) = of k (N × Q) (1, q) :=
  ofSplit_values _ _ _ _ _ q n

/-- In a wreath product, the action shifts the functions. -/
theorem wreath_values (q : Q) (f : Q → D) :
    (SmashProduct.wreath k (Q := Q) (D := D)).action q (of k (Q → D) f) =
        of k (Q → D) (fun x => f (q⁻¹ * x)) ∧
      (SmashProduct.wreath k (Q := Q) (D := D)).incl (of k (Q → D) f) = of k (D ≀ᵣ Q) ⟨f, 1⟩ ∧
      ((SmashProduct.wreath k (Q := Q) (D := D)).elt q : k[D ≀ᵣ Q]) = of k (D ≀ᵣ Q) ⟨1, q⟩ :=
  ofSplit_values _ _ _ _ _ q f

/-- The action in a wreath product of groups with more than one element is not trivial. -/
theorem wreath_action_ne_one [Nontrivial k] [Nontrivial D] {q : Q} (hq : q ≠ 1) :
    (SmashProduct.wreath k (Q := Q) (D := D)).action q ≠ 1 := by
  classical
  intro h
  obtain ⟨d, hd⟩ := exists_ne (1 : D)
  have h1 := (wreath_values (k := k) q (Pi.mulSingle 1 d)).1
  rw [h] at h1
  have h2 := congrFun (of_injective h1) 1
  rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne (by simpa using hq)] at h2
  exact hd h2

end Published3
