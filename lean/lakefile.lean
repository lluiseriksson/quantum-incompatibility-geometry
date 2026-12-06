import Lake
open Lake DSL

package quantum_incompatibility where
  leanOptions := #[
    ⟨`warningAsError, true⟩
  ]

@[default_target]
lean_lib QuantumIncompatibility where
  roots := #[`QuantumIncompatibility]
