import Lake
open Lake DSL

package welthus_minif2f_lean4 where
  moreServerArgs := #[]

@[default_target]
lean_lib PureLean436 where
  srcDir := "pure_lean436"

lean_lib ErgoConjectures where
  srcDir := "ergo_conjectures"
