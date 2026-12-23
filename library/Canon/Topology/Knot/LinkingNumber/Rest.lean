import Canon.Topology.Knot.LinkingNumber


namespace ParametrizedLink

def IsLinkingNumberWithRest {n : ℕ} (L : ParametrizedLink n) (i : Fin n) (m : ℤ) : Prop :=
  ∃ (K : Fin n → ParametrizedKnot) (c : Fin n → ℤ), (∀ j z, K j z = L.toFun (j, z)) ∧
    (∀ j, j ≠ i → (K i).IsLinkingNumber (K j) (c j)) ∧ m = ∑ j ∈ Finset.univ.erase i, c j

end ParametrizedLink
