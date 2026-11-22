/* Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
   SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

   Added to ld's default script for executables: drop the sections that
   only hold metadata for the kernel (exports, the bug table, the unwind
   tables of objtool, the locations of lock prefixes, module information),
   as the kernel's own linker scripts do with most of them. */

SECTIONS
{
  /DISCARD/ : {
    *(.discard.*) *(.export_symbol) *(.modinfo) *(__bug_table)
    *(.orc_unwind) *(.orc_unwind_ip) *(.smp_locks)
    *(.init.data) *(.exit.data) *(.comment)
  }
}
INSERT AFTER .text;
