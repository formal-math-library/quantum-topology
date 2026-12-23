import Canon.Skein.Chebyshev.Threading


namespace Kauffman

theorem chebyshevFrobeniusOrder_eq (ζ : ℂˣ) (h : IsOfFinOrder ζ) :
    chebyshevFrobeniusOrder ζ = orderOf ζ / Nat.gcd (orderOf ζ) 4 ∧
      0 < chebyshevFrobeniusOrder ζ :=
  ⟨h.orderOf_pow (n := 4), (h.pow (n := 4)).orderOf_pos⟩

end Kauffman
