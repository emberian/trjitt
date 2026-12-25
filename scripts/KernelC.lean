-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.CKernel

def main (args : List String) : IO UInt32 :=
  Trjitt.Decompile.CKernel.cli args
