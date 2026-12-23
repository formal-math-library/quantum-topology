import Canon.Topology.Knot.Kontsevich.MonomialProduct
import Canon.Topology.Knot.Kontsevich.Word

/-!
# The product of monomials inside non-associative words

The non-associative words on one letter are the monomials together with an empty word. The
inclusion of monomials into words takes the product of monomials to the product of words.
-/

namespace NonAssocMonomial.ProductAgreement

/-- The product of two monomials, read as a non-associative word on one letter, is the product
of the two words. -/
theorem coe_product (u v : FreeMagma Unit) :
    ((NonAssocMonomial.product u v : FreeMagma Unit) : NonAssocWord Unit) =
      (u : NonAssocWord Unit) * (v : NonAssocWord Unit) :=
  rfl

/-- The length of the product of two monomials as a word is the sum of their lengths. -/
theorem length_coe_product (u v : FreeMagma Unit) :
    NonAssocWord.length ((NonAssocMonomial.product u v : FreeMagma Unit) : NonAssocWord Unit) =
      u.length + v.length :=
  rfl

end NonAssocMonomial.ProductAgreement
