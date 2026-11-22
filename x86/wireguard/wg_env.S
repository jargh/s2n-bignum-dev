// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Kernel data that the WireGuard image refers to directly. In the kernel
// these are variables of vmlinux; here they are part of the image's
// writable data, and the proofs state their contents as preconditions.
// Calls to kernel functions go through the PLT instead.
//
//   empty_zero_page   the zero page, read by the AEAD code for padding
//   phys_base         the physical address of the kernel image (for
//                     __pa_symbol)
//   page_offset_base  the start of the direct map of physical memory (for
//                     __va)
//   kmalloc_caches    the slab caches indexed by kzalloc
//   __preempt_count   the preemption count, a per-CPU variable that the
//                     kernel addresses through the %gs segment
// ----------------------------------------------------------------------------

        .data
        .balign 8
        .globl  phys_base
        .type   phys_base, @object
        .size   phys_base, 8
phys_base:
        .quad   0

        .globl  page_offset_base
        .type   page_offset_base, @object
        .size   page_offset_base, 8
page_offset_base:
        .quad   0

        .globl  __preempt_count
        .type   __preempt_count, @object
        .size   __preempt_count, 8
__preempt_count:
        .quad   0

        .globl  kmalloc_caches
        .type   kmalloc_caches, @object
        .size   kmalloc_caches, 4096
kmalloc_caches:
        .zero   4096

        .bss
        .balign 4096
        .globl  empty_zero_page
        .type   empty_zero_page, @object
        .size   empty_zero_page, 4096
empty_zero_page:
        .zero   4096

        .section .note.GNU-stack,"",@progbits
